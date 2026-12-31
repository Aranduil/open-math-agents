import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-! Unique degree-nine vertex with paired six-coloring: quadratic potential minimization and forest check. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.noAbsorption CanAbsorb
  QuadFrame.linear QuadFrame.maxSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

namespace E19H4H3H1Paired6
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
private def classes (A : Assign) (i : I) : S := (A.filter fun p => p.2 = i).image Prod.fst

private def cblk {M : S} (c : Paint M 6) (i : I) := (Triples M).attach.filter fun T => c T = i
private def csz {M : S} (c : Paint M 6) (i : I) : ℕ := (cblk c i).card
private def cover {M : S} (c : Paint M 6) (i : I) : B := (cblk c i).biUnion Subtype.val

private lemma mem_tc {M : S} {c : Paint M 6} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma mem_cover_iff {M : S} {c : Paint M 6} {x : V} {i : I} :
    x ∈ cover c i ↔ i ∈ tc c x := by
  simp only [cover, cblk, mem_biUnion, mem_filter, mem_attach, true_and, mem_tc]
  exact ⟨fun ⟨T, hTi, hxT⟩ => ⟨T, hxT, hTi⟩, fun ⟨T, hxT, hTi⟩ => ⟨T, hTi, hxT⟩⟩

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

private lemma pc_card {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A) (x : V) :
    (pc A x).card = ac A x := by
  unfold pc
  exact (card_image_of_injOn (by
    intro a ha b hb he
    by_contra hn
    exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2)).trans rfl

private lemma used_card {M : S} {c : Paint M 6} {A : Assign} (hc : Proper c)
    (hA : Valid c A) (x : V) : (used c A x).card = td M x + ac A x := by
  rw [used, card_union_of_disjoint, tc_card hc x, pc_card hA x]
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

private lemma rdeg_add_used_le_of_pd {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A) {x : V} {d : ℕ}
    (hpd : pd M x ≤ d) (hd : 8 ≤ d ∧ d ≤ 9) :
    rdeg M A x + (used c A x).card ≤ d + 1 := by
  have hsp := residual_split hA x
  have hbx := d_bound hM x
  rw [used_card hc hA]
  omega

private lemma double_count_nb (E : S) (A B_ : B) :
    ∑ a ∈ A, (nb E a ∩ B_).card = ∑ b ∈ B_, (nb E b ∩ A).card := by
  have h1 (S1 S2 : B) : ∑ s ∈ S1, (nb E s ∩ S2).card =
      ∑ s ∈ S1, ∑ t ∈ S2, if ({s, t} : B) ∈ E then 1 else 0 := by
    refine sum_congr rfl fun s _ => ?_
    rw [sum_boole, Nat.cast_id]
    congr 1; ext t; simp [mem_nb, and_comm]
  rw [h1 A B_, h1 B_ A, sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [pair_comm]

-- ============================================================
-- Section 2: Phi-minimality and local moves
-- ============================================================

private lemma exists_min_phi_max_rdeg {M : S} (c : Paint M 6) (x0 : V) :
    ∃ A : Assign, Valid c A ∧
      (∀ D : Assign, Valid c D → phi M A ≤ phi M D) ∧
      (∀ D : Assign, Valid c D → phi M D = phi M A → rdeg M D x0 ≤ rdeg M A x0) := by
  classical
  let score (D : Assign) : ℕ := 100 * phi M D + (12 - rdeg M D x0)
  have hex : ∃ n : ℕ, ∃ D : Assign, Valid c D ∧ score D = n :=
    ⟨score ∅, ∅, ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩, rfl⟩
  obtain ⟨A, hA, hm⟩ := Nat.find_spec hex
  have hminS : ∀ D : Assign, Valid c D → score A ≤ score D := fun D hD =>
    hm.symm ▸ Nat.find_min' hex ⟨D, hD, rfl⟩
  have hrle : ∀ D : Assign, rdeg M D x0 ≤ 12 := fun D => by
    have hrem2 : ∀ e ∈ remaining M D, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
    rw [rdeg, ← nb_card hrem2]
    exact (card_le_univ _).trans (by simp)
  refine ⟨A, hA, fun D hD => ?_, fun D hD hpeq => ?_⟩
  · have hs := hminS D hD; dsimp only [score] at hs; have := hrle A; have := hrle D; omega
  · have hs := hminS D hD; dsimp only [score] at hs; rw [hpeq] at hs
    have := hrle A; have := hrle D; omega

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

private lemma no_add_gt {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    6 ≤ (used c A x).card + (used c A y).card := by
  have hun := no_add hA hmin he
  have hle := card_union_le (used c A x) (used c A y)
  rw [hun, card_univ, Fintype.card_fin] at hle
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
-- Section 3: PairedSix cover bounds
-- ============================================================

private lemma block_inter_cover_le {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hpair : ∀ i, csz c i ≤ 2) {i j : I} (hij : i ≠ j)
    {T : ↑(Triples M)} (hT : c T = j) : (T.1 ∩ cover c i).card ≤ 2 := by
  have hsub : T.1 ∩ cover c i ⊆ (cblk c i).biUnion (fun U => T.1 ∩ U.1) := by
    intro v hv
    obtain ⟨hvT, hvc⟩ := mem_inter.mp hv
    obtain ⟨U, hU, hvU⟩ := mem_biUnion.mp hvc
    exact mem_biUnion.mpr ⟨U, hU, mem_inter.mpr ⟨hvT, hvU⟩⟩
  calc (T.1 ∩ cover c i).card
      ≤ ((cblk c i).biUnion (fun U => T.1 ∩ U.1)).card := card_le_card hsub
    _ ≤ ∑ U ∈ cblk c i, (T.1 ∩ U.1).card := card_biUnion_le
    _ ≤ ∑ _U ∈ cblk c i, 1 := sum_le_sum fun U hU => by
        have hne : T.1 ≠ U.1 := fun eq => hij.symm (by
          have hTU : T = U := Subtype.ext eq
          rw [← hT, hTU, (mem_filter.mp hU).2])
        exact QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
          U.1 (QuadCore.subset hM (mem_filter.mp U.2).1) hne
    _ = csz c i := by simp [csz]
    _ ≤ 2 := hpair i

private lemma cover_inter_le_four {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hpair : ∀ i, csz c i ≤ 2) {i j : I} (hij : i ≠ j) :
    (cover c i ∩ cover c j).card ≤ 4 := by
  have hsub : cover c i ∩ cover c j ⊆ (cblk c j).biUnion (fun T => T.1 ∩ cover c i) := by
    intro v hv
    obtain ⟨hvi, hvj⟩ := mem_inter.mp hv
    obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hvj
    exact mem_biUnion.mpr ⟨T, hT, mem_inter.mpr ⟨hvT, hvi⟩⟩
  calc (cover c i ∩ cover c j).card
      ≤ ((cblk c j).biUnion (fun T => T.1 ∩ cover c i)).card := card_le_card hsub
    _ ≤ ∑ T ∈ cblk c j, (T.1 ∩ cover c i).card := card_biUnion_le
    _ ≤ ∑ _T ∈ cblk c j, 2 := sum_le_sum fun T hT =>
        block_inter_cover_le hL hM hpair hij (mem_filter.mp hT).2
    _ = 2 * csz c j := by simp [csz, mul_comm]
    _ ≤ 4 := by have := hpair j; omega

private lemma pair_cov_le_16 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hpair : ∀ i, csz c i ≤ 2) {Y : B} (hY : Y.card = 7)
    {F : Finset I} (hF : F.card = 3) :
    ∑ i ∈ F, (Y ∩ cover c i).card ≤ 16 := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := card_eq_three.mp hF
  have hstep (i j : I) (hij : i ≠ j) :
      ((Y ∩ cover c i).card = 7 → (Y ∩ cover c j).card ≤ 4) ∧
      ((Y ∩ cover c i).card = 6 → (Y ∩ cover c j).card ≤ 5) := by
    constructor
    · intro h7
      have hsub : Y ⊆ cover c i := by
        have := eq_of_subset_of_card_le (inter_subset_left (s₁ := Y) (s₂ := cover c i)) (by omega)
        intro v hv; exact (mem_inter.mp (this ▸ hv)).2
      have hsub2 : Y ∩ cover c j ⊆ cover c i ∩ cover c j :=
        fun v hv => mem_inter.mpr ⟨hsub (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
      exact (card_le_card hsub2).trans (cover_inter_le_four hL hM hpair hij)
    · intro h6
      have hsub2 : Y ∩ cover c j ⊆ (Y \ cover c i) ∪ (cover c i ∩ cover c j) := by
        intro v hv
        obtain ⟨hvY, hvj⟩ := mem_inter.mp hv
        by_cases hvi : v ∈ cover c i
        · exact mem_union_right _ (mem_inter.mpr ⟨hvi, hvj⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hvY, hvi⟩)
      have hsd := card_sdiff_add_card_inter Y (cover c i)
      have hle1 := (card_le_card hsub2).trans (card_union_le _ _)
      have hle4 := cover_inter_le_four hL hM hpair hij
      omega
  have ha7 : (Y ∩ cover c a).card ≤ 7 := (card_le_card inter_subset_left).trans hY.le
  have hb7 : (Y ∩ cover c b).card ≤ 7 := (card_le_card inter_subset_left).trans hY.le
  have hd7 : (Y ∩ cover c d).card ≤ 7 := (card_le_card inter_subset_left).trans hY.le
  have hsum : ∑ i ∈ ({a, b, d} : Finset I), (Y ∩ cover c i).card =
      (Y ∩ cover c a).card + (Y ∩ cover c b).card + (Y ∩ cover c d).card := by
    rw [sum_insert (by simp [hab, had]), sum_insert (by simp [hbd]), sum_singleton]; omega
  rw [hsum]
  have hab' := hstep a b hab; have had' := hstep a d had
  have hba' := hstep b a hab.symm; have hbd' := hstep b d hbd
  have hda' := hstep d a had.symm; have hdb' := hstep d b hbd.symm
  omega

private lemma pair_cov_le_21 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hpair : ∀ i, csz c i ≤ 2) {Y : B} (hY : Y.card = 7)
    {F : Finset I} (hF : F.card = 4) :
    7 ≤ ∑ i ∈ F, (Y \ cover c i).card := by
  have hcov : ∑ i ∈ F, (Y ∩ cover c i).card ≤ 21 := by
    have h3 : 3 * ∑ i ∈ F, (Y ∩ cover c i).card =
        ∑ j ∈ F, ∑ i ∈ F.erase j, (Y ∩ cover c i).card := by
      have h1 : ∑ j ∈ F, ∑ i ∈ F.erase j, (Y ∩ cover c i).card =
          ∑ j ∈ F, ((∑ i ∈ F, (Y ∩ cover c i).card) - (Y ∩ cover c j).card) := by
        refine sum_congr rfl fun j hj => ?_
        have := add_sum_erase F (fun i => (Y ∩ cover c i).card) hj
        omega
      rw [h1]
      have hle : ∀ j ∈ F, (Y ∩ cover c j).card ≤ ∑ i ∈ F, (Y ∩ cover c i).card :=
        fun j hj => single_le_sum (f := fun i => (Y ∩ cover c i).card) (fun _ _ => Nat.zero_le _) hj
      have h2 : (∑ j ∈ F, ((∑ i ∈ F, (Y ∩ cover c i).card) - (Y ∩ cover c j).card)) +
          ∑ j ∈ F, (Y ∩ cover c j).card =
          ∑ _j ∈ F, ∑ i ∈ F, (Y ∩ cover c i).card := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j hj => Nat.sub_add_cancel (hle j hj)
      rw [sum_const, smul_eq_mul, hF] at h2
      omega
    have h64 : ∑ j ∈ F, ∑ i ∈ F.erase j, (Y ∩ cover c i).card ≤ 64 := by
      calc ∑ j ∈ F, ∑ i ∈ F.erase j, (Y ∩ cover c i).card
          ≤ ∑ _j ∈ F, 16 := sum_le_sum fun j hj =>
            pair_cov_le_16 hL hM hpair hY (by rw [card_erase_of_mem hj, hF])
        _ = 64 := by rw [sum_const, smul_eq_mul, hF]
    omega
  have htot : (∑ i ∈ F, (Y \ cover c i).card) + (∑ i ∈ F, (Y ∩ cover c i).card) = 28 := by
    rw [← sum_add_distrib]
    calc ∑ i ∈ F, ((Y \ cover c i).card + (Y ∩ cover c i).card)
        = ∑ _i ∈ F, 7 := sum_congr rfl fun i _ => by rw [card_sdiff_add_card_inter, hY]
      _ = 28 := by rw [sum_const, smul_eq_mul, hF]
  omega

-- ============================================================
-- Section 4: rdeg ≤ 6 for all vertices
-- ============================================================

private lemma rdeg_le_seven_ne {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpair : ∀ i, csz c i ≤ 2)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) : rdeg M A x ≤ 7 := by
  by_contra! hgt
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hsp := residual_split hA x
  have hdx := huniq x hxx0
  have hrx8 : rdeg M A x = 8 := by omega
  have hux1 : (used c A x).card ≤ 1 := by
    have := rdeg_add_used_le_of_pd hM hc hA hdx (by omega); omega
  let Y := nb (remaining M A) x
  have hY8 : Y.card = 8 := by rw [nb_card hrem2]; exact hrx8
  obtain ⟨Y', hY'sub, hY'7⟩ := exists_subset_card_eq (show 7 ≤ Y.card by omega)
  have hFge5 : 5 ≤ ((univ : Finset I) \ used c A x).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨F, hFsub, hF4⟩ := exists_subset_card_eq (show 4 ≤ ((univ : Finset I) \ used c A x).card by omega)
  have hlow7 := pair_cov_le_21 hL hM hpair hY'7 hF4
  let W := (univ : B) \ insert x Y
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW3 : W.card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY8]
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y').Nonempty
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y', ∃ z ∈ W, p.1 = {y, z} ∧ 7 ≤ rdeg M A z := by
    obtain ⟨hpA, hiF, y, hyp⟩ := mem_filter.mp hp
    obtain ⟨hye, hyY'⟩ := mem_inter.mp hyp
    have hyY : y ∈ Y := hY'sub hyY'
    have hix : p.2 ∉ used c A x := (mem_sdiff.mp (hFsub hiF)).2
    obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
    have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
    obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hix
    have hzY : z ∉ Y := by
      intro hz
      by_cases hzx0 : z = x0
      · have hp'' : (({z, y} : B), p.2) ∈ A := by rwa [pair_comm]
        obtain ⟨_, hry⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hz) hp'' hix
        have hyx0 : y ≠ x0 := fun e => hyz (e.trans hzx0.symm).symm
        have h9y := rdeg_add_used_le_of_pd hM hc hA (huniq y hyx0) (by omega)
        have h6 := no_add_gt hA hmin (mem_nb.mp hyY)
        omega
      · have h9z := rdeg_add_used_le_of_pd hM hc hA (huniq z hzx0) (by omega)
        have h6 := no_add_gt hA hmin (mem_nb.mp hz)
        omega
    exact ⟨y, hyY', z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩, he, by omega⟩
  have hP_ge7 : 7 ≤ P.card := by
    let Q := F.sigma fun i => Y' \ cover c i
    have hQ : Q.card = ∑ i ∈ F, (Y' \ cover c i).card := card_sigma _ _
    have hpick : ∀ q ∈ Q, ∃ p ∈ P, p.2 = q.1 ∧ q.2 ∈ p.1 := by
      intro q hq
      obtain ⟨hiF, hy⟩ := mem_sigma.mp hq
      obtain ⟨hyY', hynot⟩ := mem_sdiff.mp hy
      have hun := no_add hA hmin (mem_nb.mp (hY'sub hyY'))
      have hm : q.1 ∈ used c A x ∪ used c A q.2 := by rw [hun]; exact mem_univ _
      have hyu := (mem_union.mp hm).resolve_left (mem_sdiff.mp (hFsub hiF)).2
      have hypc : q.1 ∈ pc A q.2 := (mem_union.mp hyu).resolve_left (fun ht => hynot (mem_cover_iff.mpr ht))
      obtain ⟨p, hpA, hqp, hpi⟩ := mem_pc.mp hypc
      exact ⟨p, mem_filter.mpr ⟨hpA, hpi.symm ▸ hiF, ⟨q.2, mem_inter.mpr ⟨hqp, hyY'⟩⟩⟩, hpi, hqp⟩
    choose f hf using hpick
    have hinj : Set.InjOn (fun q => if h : q ∈ Q then f q h else (∅, 0)) Q := by
      intro q1 h1 q2 h2 heq
      have h1' : q1 ∈ Q := mem_coe.mp h1; have h2' : q2 ∈ Q := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      obtain ⟨hp1, hc1, hm1⟩ := hf q1 h1'
      obtain ⟨_, hc2, hm2⟩ := hf q2 h2'
      rw [← heq] at hc2 hm2
      have hfst : q1.1 = q2.1 := hc1.symm.trans hc2
      obtain ⟨y, hyY', z, hzW, he, _⟩ := hblock _ hp1
      have hzY' : z ∉ Y' := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem (hY'sub h))
      have hq1 : q1.2 = y := by
        rw [he] at hm1
        exact (show q1.2 = y ∨ q1.2 = z by simpa using hm1).resolve_right
          (fun e => hzY' (e ▸ (mem_sdiff.mp (mem_sigma.mp h1').2).1))
      have hq2 : q2.2 = y := by
        rw [he] at hm2
        exact (show q2.2 = y ∨ q2.2 = z by simpa using hm2).resolve_right
          (fun e => hzY' (e ▸ (mem_sdiff.mp (mem_sigma.mp h2').2).1))
      cases q1; cases q2; dsimp only at hfst hq1 hq2; subst hfst; rw [hq1, hq2]
    have hsub : Q.image (fun q => if h : q ∈ Q then f q h else (∅, 0)) ⊆ P := by
      intro p hp; obtain ⟨q, hq, rfl⟩ := mem_image.mp hp; rw [dif_pos hq]; exact (hf q hq).1
    have hle := card_le_card hsub
    rw [card_image_of_injOn hinj, hQ] at hle
    omega
  have hP_le4 : P.card ≤ 4 := by
    have hun : P ⊆ W.biUnion fun z => P.filter fun p => z ∈ p.1 := by
      intro p hp; obtain ⟨_, _, z, hzW, he, _⟩ := hblock p hp
      exact mem_biUnion.mpr ⟨z, hzW, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    calc P.card
        ≤ (W.biUnion fun z => P.filter fun p => z ∈ p.1).card := card_le_card hun
      _ ≤ ∑ z ∈ W, (P.filter fun p => z ∈ p.1).card := card_biUnion_le
      _ ≤ ∑ z ∈ W, (if z = x0 then 2 else 1) := sum_le_sum fun z hzW => by
          by_cases hne : (P.filter fun p => z ∈ p.1).Nonempty
          · obtain ⟨p, hp⟩ := hne
            obtain ⟨y, hyY', w, _, he, hrw⟩ := hblock p (mem_filter.mp hp).1
            have hznotY' : z ∉ Y' := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem (hY'sub h))
            have hzw : z = w := by
              have hz1 := (mem_filter.mp hp).2
              rw [he] at hz1
              exact (show z = y ∨ z = w by simpa using hz1).resolve_left (fun e => hznotY' (e ▸ hyY'))
            subst hzw
            have hsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun q hq =>
              mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
            have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z := card_le_card hsub
            have hspz := residual_split hA z
            split_ifs with hzx0
            · subst hzx0; omega
            · have := huniq z hzx0; omega
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
      _ ≤ 4 := by
          have h1 : ∑ z ∈ W, (if z = x0 then 2 else 1) =
              ∑ z ∈ W, 1 + ∑ z ∈ W, (if z = x0 then 1 else 0) := by
            rw [← sum_add_distrib]; refine sum_congr rfl fun z _ => by split_ifs <;> omega
          rw [h1, sum_const, smul_eq_mul, mul_one, hW3, sum_ite_eq']
          split_ifs <;> omega
  omega

private lemma s6_triangle_free {L M : S} (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {a b d : V} (ha : 6 ≤ rdeg M A a) (hb : 6 ≤ rdeg M A b) (hd : 6 ≤ rdeg M A d)
    (hab : ({a, b} : B) ∈ remaining M A) (had : ({a, d} : B) ∈ remaining M A)
    (hbd : ({b, d} : B) ∈ remaining M A) : False := by
  have kill_two {u v w : V} (hux : u ≠ x0) (hvx : v ≠ x0)
      (hu : 6 ≤ rdeg M A u) (hv : 6 ≤ rdeg M A v) (hw : 6 ≤ rdeg M A w)
      (huv : ({u, v} : B) ∈ remaining M A) (huw : ({u, w} : B) ∈ remaining M A)
      (hvw : ({v, w} : B) ∈ remaining M A) : False := by
    have h9u := rdeg_add_used_le_of_pd hM hc hA (huniq u hux) (by omega)
    have h9v := rdeg_add_used_le_of_pd hM hc hA (huniq v hvx) (by omega)
    have h10w : rdeg M A w + (used c A w).card ≤ 10 := by
      by_cases hwx : w = x0
      · subst hwx; exact rdeg_add_used_le_of_pd hM hc hA hx0_pd.le (by omega)
      · have := rdeg_add_used_le_of_pd hM hc hA (huniq w hwx) (by omega); omega
    have h6uv := no_add_gt hA hmin huv
    have hcu : (used c A u).card = 3 := by omega
    have hcv : (used c A v).card = 3 := by omega
    have hdisj : Disjoint (used c A u) (used c A v) := by
      have h := card_union_add_card_inter (used c A u) (used c A v)
      rw [no_add hA hmin huv, card_univ, Fintype.card_fin] at h
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have hsub : univ ⊆ used c A w := by
      intro i _
      by_cases hiu : i ∈ used c A u
      · have hiv : i ∉ used c A v := disjoint_left.mp hdisj hiu
        have hm : i ∈ used c A v ∪ used c A w := by rw [no_add hA hmin hvw]; exact mem_univ _
        exact (mem_union.mp hm).resolve_left hiv
      · have hm : i ∈ used c A u ∪ used c A w := by rw [no_add hA hmin huw]; exact mem_univ _
        exact (mem_union.mp hm).resolve_left hiu
    have h6w : 6 ≤ (used c A w).card := by
      have := card_le_card hsub; rwa [card_univ, Fintype.card_fin] at this
    omega
  have hab_ne := mem_pair_ne (mem_sdiff.mp hab).1
  have had_ne := mem_pair_ne (mem_sdiff.mp had).1
  have hbd_ne := mem_pair_ne (mem_sdiff.mp hbd).1
  by_cases ha0 : a = x0
  · subst ha0
    exact kill_two hab_ne.symm had_ne.symm hb hd ha hbd
      (by rwa [pair_comm]) (by rwa [pair_comm])
  · by_cases hb0 : b = x0
    · subst hb0
      exact kill_two ha0 hbd_ne.symm ha hd hb had hab (by rwa [pair_comm])
    · exact kill_two ha0 hb0 ha hb hd hab had hbd

set_option maxHeartbeats 1200000 in
private lemma rdeg_le_six_ne {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpair : ∀ i, csz c i ≤ 2)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) : rdeg M A x ≤ 6 := by
  by_contra! hgt
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hle7 := rdeg_le_seven_ne hL hM hx0_pd huniq hc hpair hA hmin hxx0
  have hrx7 : rdeg M A x = 7 := by omega
  have hdx := huniq x hxx0
  have h9x := rdeg_add_used_le_of_pd hM hc hA hdx (by omega)
  have hux2 : (used c A x).card ≤ 2 := by omega
  have hFge4 : 4 ≤ ((univ : Finset I) \ used c A x).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨F, hFsub, hF4⟩ := exists_subset_card_eq hFge4
  let U := (univ : Finset I) \ F
  have hU2 : U.card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hF4]
  obtain ⟨c0, c1, hc01, hUeq⟩ := card_eq_two.mp hU2
  have hc0U : c0 ∈ U := hUeq ▸ mem_insert_self c0 {c1}
  have hc1U : c1 ∈ U := hUeq ▸ mem_insert_of_mem (mem_singleton_self c1)
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  have hlow7 := pair_cov_le_21 hL hM hpair hY7 hF4
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 6 ≤ rdeg M A z := by
    obtain ⟨hpA, hiF, y, hyp⟩ := mem_filter.mp hp
    obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
    have hix : p.2 ∉ used c A x := (mem_sdiff.mp (hFsub hiF)).2
    obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
    have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
    obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hix
    have hzY : z ∉ Y := by
      intro hz
      by_cases hzx0 : z = x0
      · have hp'' : (({z, y} : B), p.2) ∈ A := by rwa [pair_comm]
        obtain ⟨_, hry⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hz) hp'' hix
        have hyx0 : y ≠ x0 := fun e => hyz (e.trans hzx0.symm).symm
        have h9y := rdeg_add_used_le_of_pd hM hc hA (huniq y hyx0) (by omega)
        have h6 := no_add_gt hA hmin (mem_nb.mp hyY)
        omega
      · have h9z := rdeg_add_used_le_of_pd hM hc hA (huniq z hzx0) (by omega)
        have h6 := no_add_gt hA hmin (mem_nb.mp hz)
        omega
    exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩, he, by omega⟩
  let Z := P.biUnion fun p => p.1 \ Y
  let pz (z : V) := P.filter fun p => z ∈ p.1
  let ay (y : V) := (P.filter fun p => y ∈ p.1).card
  let by_ (y : V) := (used c A y ∩ U).card
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hzY {z : V} (hz : z ∈ Z) : z ∉ Y := fun h => (mem_sdiff.mp (hZW hz)).2 (mem_insert_of_mem h)
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hxZ : x ∉ Z := fun h => hxW (hZW h)
  have hpz_mem {p : Entry} (hp : p ∈ P) : ∃! z ∈ Z, z ∈ p.1 := by
    obtain ⟨y, hy, z, hzW, he, _⟩ := hblock p hp
    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
    have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
    refine ⟨z, ⟨hzZ, by simp [he]⟩, fun w ⟨hwZ, hwp⟩ => ?_⟩
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_left (fun e => hzY hwZ (e ▸ hy))
  have hpy_mem {p : Entry} (hp : p ∈ P) : ∃! y ∈ Y, y ∈ p.1 := by
    obtain ⟨y, hy, z, hzW, he, _⟩ := hblock p hp
    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
    refine ⟨y, ⟨hy, by simp [he]⟩, fun w ⟨hwY, hwp⟩ => ?_⟩
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_right (fun e => hzY' (e ▸ hwY))
  have hP_ge7 : 7 ≤ P.card := by
    let Q := F.sigma fun i => Y \ cover c i
    have hQ : Q.card = ∑ i ∈ F, (Y \ cover c i).card := card_sigma _ _
    have hpick : ∀ q ∈ Q, ∃ p ∈ P, p.2 = q.1 ∧ q.2 ∈ p.1 := by
      intro q hq
      obtain ⟨hiF, hy⟩ := mem_sigma.mp hq
      obtain ⟨hyY, hynot⟩ := mem_sdiff.mp hy
      have hun := no_add hA hmin (mem_nb.mp hyY)
      have hm : q.1 ∈ used c A x ∪ used c A q.2 := by rw [hun]; exact mem_univ _
      have hyu := (mem_union.mp hm).resolve_left (mem_sdiff.mp (hFsub hiF)).2
      have hypc : q.1 ∈ pc A q.2 := (mem_union.mp hyu).resolve_left (fun ht => hynot (mem_cover_iff.mpr ht))
      obtain ⟨p, hpA, hqp, hpi⟩ := mem_pc.mp hypc
      exact ⟨p, mem_filter.mpr ⟨hpA, hpi.symm ▸ hiF, ⟨q.2, mem_inter.mpr ⟨hqp, hyY⟩⟩⟩, hpi, hqp⟩
    choose f hf using hpick
    have hinj : Set.InjOn (fun q => if h : q ∈ Q then f q h else (∅, 0)) Q := by
      intro q1 h1 q2 h2 heq
      have h1' : q1 ∈ Q := mem_coe.mp h1; have h2' : q2 ∈ Q := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      obtain ⟨hp1, hc1, hm1⟩ := hf q1 h1'
      obtain ⟨_, hc2, hm2⟩ := hf q2 h2'
      rw [← heq] at hc2 hm2
      have hfst : q1.1 = q2.1 := hc1.symm.trans hc2
      obtain ⟨y, _, huniqY⟩ := hpy_mem hp1
      have hq1 : q1.2 = y := huniqY q1.2 ⟨(mem_sdiff.mp (mem_sigma.mp h1').2).1, hm1⟩
      have hq2 : q2.2 = y := huniqY q2.2 ⟨(mem_sdiff.mp (mem_sigma.mp h2').2).1, hm2⟩
      cases q1; cases q2; dsimp only at hfst hq1 hq2; subst hfst; rw [hq1, hq2]
    have hsub : Q.image (fun q => if h : q ∈ Q then f q h else (∅, 0)) ⊆ P := by
      intro p hp; obtain ⟨q, hq, rfl⟩ := mem_image.mp hp; rw [dif_pos hq]; exact (hf q hq).1
    have hle := card_le_card hsub
    rw [card_image_of_injOn hinj, hQ] at hle
    omega
  have hpz_sum : P.card = ∑ z ∈ Z, (pz z).card := by
    have hun : P = Z.biUnion pz := by
      ext p; simp only [mem_biUnion, pz, mem_filter]
      exact ⟨fun hp => by obtain ⟨z, ⟨hzZ, hzp⟩, _⟩ := hpz_mem hp; exact ⟨z, hzZ, hp, hzp⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    rw [hun, card_biUnion (fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro p hpa hpb
      obtain ⟨_, _, hu⟩ := hpz_mem (mem_filter.mp hpa).1
      exact hab ((hu a ⟨ha, (mem_filter.mp hpa).2⟩).trans (hu b ⟨hb, (mem_filter.mp hpb).2⟩).symm))]
  have hay_sum : P.card = ∑ y ∈ Y, ay y := by
    have hun : P = Y.biUnion fun y => P.filter fun p => y ∈ p.1 := by
      ext p; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hp => by obtain ⟨y, ⟨hyY, hyp⟩, _⟩ := hpy_mem hp; exact ⟨y, hyY, hp, hyp⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    rw [hun, card_biUnion (fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro p hpa hpb
      obtain ⟨_, _, hu⟩ := hpy_mem (mem_filter.mp hpa).1
      exact hab ((hu a ⟨ha, (mem_filter.mp hpa).2⟩).trans (hu b ⟨hb, (mem_filter.mp hpb).2⟩).symm))]
  have hz_info (z : V) (hz : z ∈ Z) :
      1 ≤ (pz z).card ∧ (pz z).card ≤ ac A z ∧ 6 ≤ rdeg M A z ∧
      (z ≠ x0 → ac A z ≤ 2 ∧ (used c A z).card ≤ 3) ∧
      (z = x0 → ac A z ≤ 3 ∧ (used c A z).card ≤ 4) := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, _, he, hrw⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hpos : 1 ≤ (pz z).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have hsub : pz z ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    have hspz := residual_split hA z
    refine ⟨hpos, card_le_card hsub, hrw, fun hzx0 => ?_, fun hzx0 => ?_⟩
    · have := huniq z hzx0; have := rdeg_add_used_le_of_pd hM hc hA this (by omega); omega
    · subst hzx0; have := rdeg_add_used_le_of_pd hM hc hA hx0_pd.le (by omega); omega
  -- Pointwise bounds on y ∈ Y
  have hy_bound (y : V) (hy : y ∈ Y) :
      (nb E y ∩ Z).card + by_ y ≤ 2 + ay y ∧ (nb E y ∩ Z).card + ay y ≤ Z.card := by
    have hFsuby : F ⊆ used c A y := by
      intro i hiF
      have hun := no_add hA hmin (mem_nb.mp hy)
      have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (mem_sdiff.mp (hFsub hiF)).2
    have huy_eq : (used c A y).card = 4 + by_ y := by
      have hsp := card_sdiff_add_card_inter (used c A y) U
      have h1 : used c A y \ U = F := by
        ext i; simp only [mem_sdiff, U, mem_univ, true_and, not_not]
        exact ⟨fun h => h.2, fun h => ⟨hFsuby h, h⟩⟩
      rw [h1, hF4] at hsp; exact hsp.symm
    have hay_eq : (pc A y ∩ F).card = ay y := by
      refine (card_bij (fun p _ => p.2) ?_ ?_ ?_).symm
      · intro p hp
        obtain ⟨hpP, hyp⟩ := mem_filter.mp hp
        obtain ⟨hpA, hiF, _⟩ := mem_filter.mp hpP
        exact mem_inter.mpr ⟨mem_pc.mpr ⟨p, hpA, hyp, rfl⟩, hiF⟩
      · intro p hp q hq heq
        by_contra hne
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
        have hqA := (mem_filter.mp (mem_filter.mp hq).1).1
        exact disjoint_left.mp ((hA.2 p hpA q hqA hne).2 heq)
          (mem_filter.mp hp).2 (mem_filter.mp hq).2
      · intro i hi
        obtain ⟨hipc, hiF⟩ := mem_inter.mp hi
        obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hipc
        exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpi.symm ▸ hiF, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, hpi⟩
    have htd_lb : 4 ≤ (tc c y).card + ay y := by
      have hsub : F ⊆ tc c y ∪ (pc A y ∩ F) := by
        intro i hiF
        rcases mem_union.mp (hFsuby hiF) with ht | hp
        · exact mem_union_left _ ht
        · exact mem_union_right _ (mem_inter.mpr ⟨hp, hiF⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [hF4, hay_eq] at hle; exact hle
    have hdegZ_le : (nb E y ∩ Z).card + 1 ≤ rdeg M A y := by
      have hsub : insert x (nb E y ∩ Z) ⊆ nb E y := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw
        · exact mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hy)
        · exact (mem_inter.mp hw).1
      have hxnot : x ∉ nb E y ∩ Z := fun h => hxZ (mem_inter.mp h).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hxnot, nb_card hrem2] at hle; exact hle
    have hsp := residual_split hA y
    have hby_bd := d_bound hM y
    have huc := used_card hc hA y
    have htc := tc_card hc y
    constructor
    · omega
    · let PyZ : B := Z.filter fun z => ∃ p ∈ P, p.1 = {y, z}
      have hPyZ_sub : PyZ ⊆ Z := filter_subset _ _
      have hPyZ_disj : Disjoint (nb E y ∩ Z) PyZ := by
        rw [disjoint_left]; intro z hzE hzP
        obtain ⟨p, hpP, hp1⟩ := (mem_filter.mp hzP).2
        have hpA := (mem_filter.mp hpP).1
        have heE := mem_nb.mp (mem_inter.mp hzE).1
        exact (mem_sdiff.mp heE).2 (mem_image.mpr ⟨p, hpA, hp1⟩)
      have hay_le : ay y ≤ PyZ.card := by
        have hpick : ∀ p ∈ P.filter (fun p => y ∈ p.1), ∃ z ∈ PyZ, p.1 = {y, z} := by
          intro p hp
          obtain ⟨hpP, hyp⟩ := mem_filter.mp hp
          obtain ⟨y', hy', z, hzW, hp1, _⟩ := hblock p hpP
          have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
          have hyy' : y = y' := by
            rw [hp1] at hyp
            exact (show y = y' ∨ y = z by simpa using hyp).resolve_right (fun e => hzY' (e ▸ hy))
          subst hyy'
          have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hpP, mem_sdiff.mpr ⟨by simp [hp1], hzY'⟩⟩
          exact ⟨z, mem_filter.mpr ⟨hzZ, p, hpP, hp1⟩, hp1⟩
        choose g hg using hpick
        refine card_le_card_of_injOn (fun p => if h : p ∈ P.filter (fun p => y ∈ p.1) then g p h else x) ?_ ?_
        · intro p hp; have hp' := mem_coe.mp hp; simp only [hp', dite_true]; exact (hg p hp').1
        · intro p1 h1 p2 h2 heq
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
          dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          have h1A := (mem_filter.mp (mem_filter.mp h1').1).1
          have h2A := (mem_filter.mp (mem_filter.mp h2').1).1
          exact (hA.2 p1 h1A p2 h2A hne).1 ((hg p1 h1').2.trans (heq ▸ (hg p2 h2').2.symm))
      have hle := card_le_card (union_subset (inter_subset_right (s₁ := nb E y)) hPyZ_sub)
      rw [card_union_of_disjoint hPyZ_disj] at hle
      omega
  -- Global counting inequality: ∑_{z ∈ Z} deg_Y(z) + ∑_{y ∈ Y} by_(y) ≤ 14 + P.card
  have hsum_main : (∑ z ∈ Z, (nb E z ∩ Y).card) + (∑ y ∈ Y, by_ y) ≤ 14 + P.card := by
    rw [double_count_nb E Z Y, hay_sum, ← sum_add_distrib]
    calc ∑ y ∈ Y, ((nb E y ∩ Z).card + by_ y)
        ≤ ∑ y ∈ Y, (2 + ay y) := sum_le_sum fun y hy => (hy_bound y hy).1
      _ = 14 + ∑ y ∈ Y, ay y := by rw [sum_add_distrib, sum_const, smul_eq_mul, hY7]
  -- Split ∑ by_ y into Y0 + Y1
  let Y0 := Y.filter fun y => c0 ∈ used c A y
  let Y1 := Y.filter fun y => c1 ∈ used c A y
  have hby_sum : ∑ y ∈ Y, by_ y = Y0.card + Y1.card := by
    have hpt (y : V) : by_ y = (if c0 ∈ used c A y then 1 else 0) + (if c1 ∈ used c A y then 1 else 0) := by
      dsimp only [by_]; rw [hUeq]
      by_cases h0 : c0 ∈ used c A y <;> by_cases h1 : c1 ∈ used c A y
      · have heq : used c A y ∩ {c0, c1} = {c0, c1} := by ext i; simp [h0, h1]
        rw [heq, card_pair hc01]; simp [h0, h1]
      · have heq : used c A y ∩ {c0, c1} = {c0} := by
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hi, h⟩ => h.elim id (fun e => (h1 (e ▸ hi)).elim), fun e => ⟨e ▸ h0, Or.inl e⟩⟩
        rw [heq, card_singleton]; simp [h0, h1]
      · have heq : used c A y ∩ {c0, c1} = {c1} := by
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hi, h⟩ => h.elim (fun e => (h0 (e ▸ hi)).elim) id, fun e => ⟨e ▸ h1, Or.inr e⟩⟩
        rw [heq, card_singleton]; simp [h0, h1]
      · have heq : used c A y ∩ {c0, c1} = ∅ := by
          ext i; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨hi, rfl | rfl⟩; exact h0 hi; exact h1 hi
        rw [heq, card_empty]; simp [h0, h1]
    simp_rw [hpt, sum_add_distrib, sum_boole, Nat.cast_id]
    rfl
  have hY0_ge {z : V} (hz0 : c0 ∉ used c A z) : (nb E z ∩ Y).card ≤ Y0.card := by
    refine card_le_card fun y hy => ?_
    obtain ⟨hyz, hyY⟩ := mem_inter.mp hy
    have hun := no_add hA hmin (mem_nb.mp hyz)
    have hm : c0 ∈ used c A z ∪ used c A y := by rw [hun]; exact mem_univ _
    exact mem_filter.mpr ⟨hyY, (mem_union.mp hm).resolve_left hz0⟩
  have hY1_ge {z : V} (hz1 : c1 ∉ used c A z) : (nb E z ∩ Y).card ≤ Y1.card := by
    refine card_le_card fun y hy => ?_
    obtain ⟨hyz, hyY⟩ := mem_inter.mp hy
    have hun := no_add hA hmin (mem_nb.mp hyz)
    have hm : c1 ∈ used c A z ∪ used c A y := by rw [hun]; exact mem_univ _
    exact mem_filter.mpr ⟨hyY, (mem_union.mp hm).resolve_left hz1⟩
  -- Degree decomposition for z ∈ Z
  have hdeg_split (z : V) (hz : z ∈ Z) :
      6 ≤ (nb E z ∩ Y).card + (nb E z ∩ Z).card + (W \ Z).card := by
    have hsub : nb E z ⊆ (nb E z ∩ Y) ∪ (nb E z ∩ Z) ∪ (W \ Z) := by
      intro w hw
      by_cases hwY : w ∈ Y
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hw, hwY⟩))
      · have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hw; rw [pair_comm] at h; exact hzY hz (mem_nb.mpr h)
        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        by_cases hwZ : w ∈ Z
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hw, hwZ⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwW, hwZ⟩)
    have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [nb_card hrem2] at hle
    change rdeg M A z ≤ (nb E z ∩ Y).card + (nb E z ∩ Z).card + (W \ Z).card at hle
    have hrz := (hz_info z hz).2.2.1
    omega
  -- Triangle-free degree sum on any edge in Z
  have hedge_degZ {a b : V} (ha : a ∈ Z) (hb : b ∈ Z) (hab : ({a, b} : B) ∈ E) :
      (nb E a ∩ Z).card + (nb E b ∩ Z).card ≤ Z.card := by
    have hdisj : Disjoint (nb E a ∩ Z) (nb E b ∩ Z) := by
      rw [disjoint_left]; intro d hda hdb
      exact s6_triangle_free hM hx0_pd huniq hc hA hmin
        (hz_info a ha).2.2.1 (hz_info b hb).2.2.1 (hz_info d (mem_inter.mp hda).2).2.2.1
        hab (mem_nb.mp (mem_inter.mp hda).1) (mem_nb.mp (mem_inter.mp hdb).1)
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hZle4 : Z.card ≤ 4 := by rw [← hW4]; exact card_le_card hZW
  have hZge3 : 3 ≤ Z.card := by
    by_contra! hle2
    have hPle5 : P.card ≤ 5 := by
      rw [hpz_sum]
      calc ∑ z ∈ Z, (pz z).card
          ≤ ∑ z ∈ Z, (if z = x0 then 3 else 2) := sum_le_sum fun z hz => by
              have hi := hz_info z hz; split_ifs with h
              · have := hi.2.2.2.2 h; omega
              · have := hi.2.2.2.1 h; omega
        _ = 2 * Z.card + ∑ z ∈ Z, (if z = x0 then 1 else 0) := by
            have h1 : ∑ z ∈ Z, (if z = x0 then 3 else 2) =
                ∑ _z ∈ Z, 2 + ∑ z ∈ Z, (if z = x0 then 1 else 0) := by
              rw [← sum_add_distrib]; refine sum_congr rfl fun z _ => by split_ifs <;> omega
            rw [h1, sum_const, smul_eq_mul, mul_comm]
        _ ≤ 5 := by rw [sum_ite_eq']; split_ifs <;> omega
    omega
  -- Split Z.card = 4 vs Z.card = 3
  rcases (show Z.card = 4 ∨ Z.card = 3 by omega) with hZ4 | hZ3
  · -- Case Z.card = 4 (so Z = W)
    have hZW_eq : Z = W := eq_of_subset_of_card_le hZW (by rw [hW4, hZ4])
    have hWZ0 : (W \ Z).card = 0 := by simp [hZW_eq]
    have hdeg4 (z : V) (hz : z ∈ Z) : 6 ≤ (nb E z ∩ Y).card + (nb E z ∩ Z).card := by
      have := hdeg_split z hz; omega
    have hPle9 : P.card ≤ 9 := by
      rw [hpz_sum]
      calc ∑ z ∈ Z, (pz z).card
          ≤ ∑ z ∈ Z, (if z = x0 then 3 else 2) := sum_le_sum fun z hz => by
              have hi := hz_info z hz; split_ifs with h
              · have := hi.2.2.2.2 h; omega
              · have := hi.2.2.2.1 h; omega
        _ = 2 * Z.card + ∑ z ∈ Z, (if z = x0 then 1 else 0) := by
            have h1 : ∑ z ∈ Z, (if z = x0 then 3 else 2) =
                ∑ _z ∈ Z, 2 + ∑ z ∈ Z, (if z = x0 then 1 else 0) := by
              rw [← sum_add_distrib]; refine sum_congr rfl fun z _ => by split_ifs <;> omega
            rw [h1, sum_const, smul_eq_mul, mul_comm]
        _ ≤ 9 := by rw [sum_ite_eq', hZ4]; split_ifs <;> omega
    let twoE := ∑ z ∈ Z, (nb E z ∩ Z).card
    have hsum24 : 24 ≤ (∑ z ∈ Z, (nb E z ∩ Y).card) + twoE := by
      dsimp only [twoE]; rw [← sum_add_distrib]
      calc 24 = ∑ _z ∈ Z, 6 := by rw [sum_const, smul_eq_mul, hZ4]
        _ ≤ ∑ z ∈ Z, ((nb E z ∩ Y).card + (nb E z ∩ Z).card) := sum_le_sum hdeg4
    -- First show twoE ≤ 8
    have htwoE_le8 : twoE ≤ 8 := by
      by_cases he : ∃ a ∈ Z, ∃ b ∈ nb E a ∩ Z, True
      · obtain ⟨a, haZ, b, hb, _⟩ := he
        obtain ⟨habE, hbZ⟩ := mem_inter.mp hb
        have hab_ne : a ≠ b := mem_pair_ne (mem_sdiff.mp (mem_nb.mp habE)).1
        have hrem2Z : (Z \ {a, b}).card = 2 := by
          rw [card_sdiff_of_subset (by intro v hv; rcases (show v = a ∨ v = b by simpa using hv) with rfl | rfl <;> assumption),
            hZ4, card_pair hab_ne]
        obtain ⟨d, e, hde, hremEq⟩ := card_eq_two.mp hrem2Z
        have hdZ : d ∈ Z := (mem_sdiff.mp (hremEq ▸ mem_insert_self d {e})).1
        have heZ : e ∈ Z := (mem_sdiff.mp (hremEq ▸ mem_insert_of_mem (mem_singleton_self e))).1
        have hda : d ≠ a := fun h => (mem_sdiff.mp (hremEq ▸ mem_insert_self d {e})).2 (by simp [h])
        have hdb : d ≠ b := fun h => (mem_sdiff.mp (hremEq ▸ mem_insert_self d {e})).2 (by simp [h])
        have hea : e ≠ a := fun h => (mem_sdiff.mp (hremEq ▸ mem_insert_of_mem (mem_singleton_self e))).2 (by simp [h])
        have heb : e ≠ b := fun h => (mem_sdiff.mp (hremEq ▸ mem_insert_of_mem (mem_singleton_self e))).2 (by simp [h])
        have hZeq : Z = {a, b, d, e} := by
          ext v; constructor
          · intro hv
            by_cases h1 : v = a ∨ v = b
            · rcases h1 with rfl | rfl <;> simp
            · have hv' : v ∈ Z \ {a, b} := mem_sdiff.mpr ⟨hv, by simpa using h1⟩
              rw [hremEq] at hv'
              rcases (show v = d ∨ v = e by simpa using hv') with rfl | rfl <;> simp
          · intro hv
            rcases (show v = a ∨ v = b ∨ v = d ∨ v = e by simpa using hv) with rfl | rfl | rfl | rfl <;> assumption
        have hsum4 : twoE = (nb E a ∩ Z).card + (nb E b ∩ Z).card + (nb E d ∩ Z).card + (nb E e ∩ Z).card := by
          dsimp only [twoE]; rw [hZeq, sum_insert (by simp [hab_ne, hda.symm, hea.symm]),
            sum_insert (by simp [hdb.symm, heb.symm]), sum_insert (by simp [hde]), sum_singleton]; omega
        have hab4 := hedge_degZ haZ hbZ (mem_nb.mp habE)
        have hde4 : (nb E d ∩ Z).card + (nb E e ∩ Z).card ≤ 4 := by
          by_cases hdeE : ({d, e} : B) ∈ E
          · have := hedge_degZ hdZ heZ hdeE; omega
          · have hd_le2 : (nb E d ∩ Z).card ≤ 2 := by
              have hsub : nb E d ∩ Z ⊆ {a, b} := by
                intro v hv
                have hvZ := (mem_inter.mp hv).2
                have hvE := mem_nb.mp (mem_inter.mp hv).1
                have hvd : v ≠ d := (mem_pair_ne (mem_sdiff.mp hvE).1).symm
                have hve : v ≠ e := fun h => hdeE (h ▸ hvE)
                rw [hZeq] at hvZ
                rcases (show v = a ∨ v = b ∨ v = d ∨ v = e by simpa using hvZ) with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact (hvd rfl).elim
                · exact (hve rfl).elim
              exact (card_le_card hsub).trans (by rw [card_pair hab_ne])
            have he_le2 : (nb E e ∩ Z).card ≤ 2 := by
              have hsub : nb E e ∩ Z ⊆ {a, b} := by
                intro v hv
                have hvZ := (mem_inter.mp hv).2
                have hvE := mem_nb.mp (mem_inter.mp hv).1
                have hve : v ≠ e := (mem_pair_ne (mem_sdiff.mp hvE).1).symm
                have hvd : v ≠ d := fun h => hdeE (by rw [pair_comm]; exact h ▸ hvE)
                rw [hZeq] at hvZ
                rcases (show v = a ∨ v = b ∨ v = d ∨ v = e by simpa using hvZ) with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact (hvd rfl).elim
                · exact (hve rfl).elim
              exact (card_le_card hsub).trans (by rw [card_pair hab_ne])
            omega
        omega
      · push Not at he
        have hzero : twoE = 0 := sum_eq_zero fun z hz => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => he z hz w hw)
        omega
    -- Now case split on edges in Z
    by_cases hne0 : twoE = 0
    · omega
    · by_cases hedge_ne : ∃ a ∈ Z, ∃ b ∈ nb E a ∩ Z, a ≠ x0 ∧ b ≠ x0
      · obtain ⟨a, haZ, b, hb, hax0, hbx0⟩ := hedge_ne
        obtain ⟨habE, hbZ⟩ := mem_inter.mp hb
        have hcu_a : (used c A a).card ≤ 3 := (hz_info a haZ).2.2.2.1 hax0 |>.2
        have hcu_b : (used c A b).card ≤ 3 := (hz_info b hbZ).2.2.2.1 hbx0 |>.2
        have h6ab := no_add_gt hA hmin (mem_nb.mp habE)
        have hdisj_ab : Disjoint (used c A a) (used c A b) := by
          have h := card_union_add_card_inter (used c A a) (used c A b)
          rw [no_add hA hmin (mem_nb.mp habE), card_univ, Fintype.card_fin] at h
          exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
        have hdeg_ab : 8 ≤ (nb E a ∩ Y).card + (nb E b ∩ Y).card := by
          have := hdeg4 a haZ; have := hdeg4 b hbZ; have := hedge_degZ haZ hbZ (mem_nb.mp habE); omega
        have hno_both (u : V) (hu : u ∈ Z) (hmiss0 : c0 ∉ used c A u) (hmiss1 : c1 ∉ used c A u) : False := by
          have hY0 := hY0_ge hmiss0
          have hY1 := hY1_ge hmiss1
          have hdu := hdeg4 u hu
          by_cases hdu3 : (nb E u ∩ Z).card ≤ 2
          · rw [hby_sum] at hsum_main; omega
          · have hdu_eq3 : (nb E u ∩ Z).card = 3 := by
              have hsub : nb E u ∩ Z ⊆ Z.erase u := fun v hv =>
                mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩
              have hle := card_le_card hsub; rw [card_erase_of_mem hu, hZ4] at hle; omega
            have hnb_eq : nb E u ∩ Z = Z.erase u := eq_of_subset_of_card_le
              (fun v hv => mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩)
              (by rw [card_erase_of_mem hu, hZ4, hdu_eq3])
            have hother1 : ∀ v ∈ Z.erase u, (nb E v ∩ Z).card = 1 := by
              intro v hv
              have hvnb : v ∈ nb E u ∩ Z := hnb_eq ▸ hv
              have hle := hedge_degZ hu (mem_erase.mp hv).2 (mem_nb.mp (mem_inter.mp hvnb).1)
              have hge1 : 1 ≤ (nb E v ∩ Z).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp (mem_inter.mp hvnb).1), hu⟩⟩
              omega
            have htwoE6 : twoE = 6 := by
              dsimp only [twoE]; rw [← add_sum_erase Z _ hu, hdu_eq3, sum_congr rfl hother1, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hu, hZ4]
            rw [hby_sum] at hsum_main; omega
        by_cases h0a : c0 ∈ used c A a
        · have h0b : c0 ∉ used c A b := disjoint_left.mp hdisj_ab h0a
          by_cases h1a : c1 ∈ used c A a
          · exact hno_both b hbZ h0b (disjoint_left.mp hdisj_ab h1a)
          · have hY0 := hY0_ge h0b; have hY1 := hY1_ge h1a
            rw [hby_sum] at hsum_main; omega
        · by_cases h1a : c1 ∈ used c A a
          · have h1b : c1 ∉ used c A b := disjoint_left.mp hdisj_ab h1a
            have hY0 := hY0_ge h0a; have hY1 := hY1_ge h1b
            rw [hby_sum] at hsum_main; omega
          · exact hno_both a haZ h0a h1a
      · -- Every edge in Z hits x0!
        push Not at hedge_ne
        have hpos_ex : ∃ a ∈ Z, ∃ b ∈ nb E a ∩ Z, True := by
          by_contra hno; push Not at hno
          exact hne0 (sum_eq_zero fun z hz => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => hno z hz w hw))
        obtain ⟨a1, ha1, b1, hb1, _⟩ := hpos_ex
        obtain ⟨hab1E, hb1Z⟩ := mem_inter.mp hb1
        have hab1_ne : a1 ≠ b1 := mem_pair_ne (mem_sdiff.mp (mem_nb.mp hab1E)).1
        have hx0Z : x0 ∈ Z := by
          by_cases h1 : a1 = x0
          · exact h1 ▸ ha1
          · have h2 : b1 = x0 := hedge_ne a1 ha1 b1 hb1 h1
            exact h2 ▸ hb1Z
        have hother_le1 : ∀ w ∈ Z.erase x0, (nb E w ∩ Z).card ≤ 1 := by
          intro w hw
          have hwx0 := (mem_erase.mp hw).1; have hwZ := (mem_erase.mp hw).2
          have hsub : nb E w ∩ Z ⊆ {x0} := by
            intro v hv; exact mem_singleton.mpr (hedge_ne w hwZ v hv hwx0)
          exact (card_le_card hsub).trans (by rw [card_singleton])
        have htwoE_eq : twoE = 2 * (nb E x0 ∩ Z).card := by
          dsimp only [twoE]
          rw [← add_sum_erase Z _ hx0Z]
          have hsum_er : ∑ w ∈ Z.erase x0, (nb E w ∩ Z).card = (nb E x0 ∩ Z).card := by
            have hpt (w : V) (hw : w ∈ Z.erase x0) : (nb E w ∩ Z).card = if w ∈ nb E x0 ∩ Z then 1 else 0 := by
              have hwx0 := (mem_erase.mp hw).1; have hwZ := (mem_erase.mp hw).2
              split_ifs with hmem
              · have hge1 : 1 ≤ (nb E w ∩ Z).card := card_pos.mpr ⟨x0, mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp (mem_inter.mp hmem).1), hx0Z⟩⟩
                have := hother_le1 w hw; omega
              · apply card_eq_zero.mpr; rw [eq_empty_iff_forall_notMem]; intro v hv
                have hvx0 : v = x0 := hedge_ne w hwZ v hv hwx0
                subst hvx0; exact hmem (mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp (mem_inter.mp hv).1), hwZ⟩)
            rw [sum_congr rfl hpt, sum_boole, Nat.cast_id]
            congr 1; ext w; simp only [mem_filter, mem_erase, mem_inter]
            exact ⟨fun ⟨⟨_, _⟩, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp h1)).1).symm, h2⟩, h1, h2⟩⟩
          omega
        have hdegx0_pos : 1 ≤ (nb E x0 ∩ Z).card := by omega
        have hdegx0_le3 : (nb E x0 ∩ Z).card ≤ 3 := by
          have hsub : nb E x0 ∩ Z ⊆ Z.erase x0 := fun v hv =>
            mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩
          have hle := card_le_card hsub; rw [card_erase_of_mem hx0Z, hZ4] at hle; omega
        obtain ⟨b, hb⟩ := card_pos.mp hdegx0_pos
        obtain ⟨hbE, hbZ⟩ := mem_inter.mp hb
        have hbx0 : b ≠ x0 := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hbE)).1).symm
        have hdegb_le1 : (nb E b ∩ Z).card ≤ 1 := hother_le1 b (mem_erase.mpr ⟨hbx0, hbZ⟩)
        have hdegYb5 : 5 ≤ (nb E b ∩ Y).card := by have := hdeg4 b hbZ; omega
        by_cases hdx2 : (nb E x0 ∩ Z).card ≤ 2
        · -- twoE ≤ 4, degY x0 ≥ 4, degY b ≥ 5; at least one color of U missed by x0 or b!
          have hdegYx04 : 4 ≤ (nb E x0 ∩ Y).card := by have := hdeg4 x0 hx0Z; omega
          have hmiss : (c0 ∉ used c A x0 ∨ c1 ∉ used c A x0) ∨ (c0 ∉ used c A b ∨ c1 ∉ used c A b) := by
            by_contra hno; push Not at hno
            have hsub : U ⊆ used c A x0 ∩ used c A b := fun i hi => by
              rw [hUeq] at hi; rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
              · exact mem_inter.mpr ⟨hno.1.1, hno.2.1⟩
              · exact mem_inter.mpr ⟨hno.1.2, hno.2.2⟩
            have h2 := (card_le_card hsub); rw [hU2] at h2
            have hcu0 := (hz_info x0 hx0Z).2.2.2.2 rfl |>.2
            have hcub := (hz_info b hbZ).2.2.2.1 hbx0 |>.2
            have hci := card_union_add_card_inter (used c A x0) (used c A b)
            rw [no_add hA hmin (mem_nb.mp hbE), card_univ, Fintype.card_fin] at hci
            omega
          rw [hby_sum] at hsum_main
          rcases hmiss with (h | h) | (h | h)
          · have := hY0_ge h; omega
          · have := hY1_ge h; omega
          · have := hY0_ge h; omega
          · have := hY1_ge h; omega
        · -- (nb E x0 ∩ Z).card = 3, twoE = 6, every w ∈ Z.erase x0 has degY w ≥ 5
          have hdx3 : (nb E x0 ∩ Z).card = 3 := by omega
          have hnb_eq : nb E x0 ∩ Z = Z.erase x0 := eq_of_subset_of_card_le
            (fun v hv => mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩)
            (by rw [card_erase_of_mem hx0Z, hZ4, hdx3])
          by_cases hP9 : P.card = 9
          · -- Must have pz x0 = 3 and pz b = 2, so td x0 ≤ 1 and td b ≤ 1 and pc ⊆ F, hence each misses a distinct U color!
            have hsum_er : ∑ w ∈ Z.erase x0, (pz w).card ≤ 6 := by
              calc ∑ w ∈ Z.erase x0, (pz w).card
                  ≤ ∑ _w ∈ Z.erase x0, 2 := sum_le_sum fun w hw => by
                      have hi := hz_info w (mem_erase.mp hw).2
                      have := hi.2.2.2.1 (mem_erase.mp hw).1; omega
                _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hx0Z, hZ4]
            have hpz_split : P.card = (pz x0).card + ∑ w ∈ Z.erase x0, (pz w).card := by
              rw [hpz_sum, ← add_sum_erase Z _ hx0Z]
            have hpz0_3 : (pz x0).card = 3 := by have := (hz_info x0 hx0Z).2.2.2.2 rfl; have := (hz_info x0 hx0Z).2.1; omega
            have hpzb_2 : (pz b).card = 2 := by
              have h1 := add_sum_erase (Z.erase x0) (fun w => (pz w).card) (mem_erase.mpr ⟨hbx0, hbZ⟩)
              have hrest : ∑ w ∈ (Z.erase x0).erase b, (pz w).card ≤ 4 := by
                calc ∑ w ∈ (Z.erase x0).erase b, (pz w).card
                    ≤ ∑ _w ∈ (Z.erase x0).erase b, 2 := sum_le_sum fun w hw => by
                        have hi := hz_info w (mem_erase.mp (mem_erase.mp hw).2).2
                        have := hi.2.2.2.1 (mem_erase.mp (mem_erase.mp hw).2).1; omega
                  _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨hbx0, hbZ⟩), card_erase_of_mem hx0Z, hZ4]
              have := (hz_info b hbZ).2.2.2.1 hbx0; have := (hz_info b hbZ).2.1; omega
            have hU_le1 (z : V) (hz : z ∈ Z) (hac_eq : (pz z).card = ac A z) (htd1 : td M z ≤ 1) :
                (used c A z ∩ U).card ≤ 1 := by
              have hpz_eq : pz z = ai A z := eq_of_subset_of_card_le
                (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩) (by rw [hac_eq]; exact le_rfl)
              have hsub : used c A z ∩ U ⊆ tc c z := by
                intro i hi; obtain ⟨hiu, hiU⟩ := mem_inter.mp hi
                refine (mem_union.mp hiu).resolve_right fun hipc => ?_
                obtain ⟨p, hpA, hzp, rfl⟩ := mem_pc.mp hipc
                have hpz_m : p ∈ pz z := hpz_eq ▸ mem_filter.mpr ⟨hpA, hzp⟩
                exact (mem_sdiff.mp hiU).2 (mem_filter.mp (mem_filter.mp hpz_m).1).2.1
              exact (card_le_card hsub).trans (by rw [tc_card hc]; exact htd1)
            have htd0 : td M x0 ≤ 1 := by have := d_bound hM x0; omega
            have htdb : td M b ≤ 1 := by
              have := residual_split hA b; have := d_bound hM b; have := (hz_info b hbZ).2.2.1; have := (hz_info b hbZ).2.1; omega
            have hU0 : (used c A x0 ∩ U).card ≤ 1 := hU_le1 x0 hx0Z (by have := (hz_info x0 hx0Z).2.1; have := (hz_info x0 hx0Z).2.2.2.2 rfl; omega) htd0
            have hUb : (used c A b ∩ U).card ≤ 1 := hU_le1 b hbZ (by have := (hz_info b hbZ).2.1; have := (hz_info b hbZ).2.2.2.1 hbx0; omega) htdb
            have hun := no_add hA hmin (mem_nb.mp hbE)
            have h0_mem : c0 ∈ used c A x0 ∪ used c A b := by rw [hun]; exact mem_univ _
            have h1_mem : c1 ∈ used c A x0 ∪ used c A b := by rw [hun]; exact mem_univ _
            have hdegYx03 : 3 ≤ (nb E x0 ∩ Y).card := by have := hdeg4 x0 hx0Z; omega
            rw [hby_sum] at hsum_main
            by_cases h0x : c0 ∈ used c A x0
            · have h1x : c1 ∉ used c A x0 := fun h1x => by
                have h2 : 2 ≤ (used c A x0 ∩ U).card := by
                  rw [← card_pair hc01]; refine card_le_card fun i hi => ?_
                  rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
                  · exact mem_inter.mpr ⟨h0x, hc0U⟩
                  · exact mem_inter.mpr ⟨h1x, hc1U⟩
                omega
              have h1b : c1 ∈ used c A b := (mem_union.mp h1_mem).resolve_left h1x
              have h0b : c0 ∉ used c A b := fun h0b => by
                have h2 : 2 ≤ (used c A b ∩ U).card := by
                  rw [← card_pair hc01]; refine card_le_card fun i hi => ?_
                  rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
                  · exact mem_inter.mpr ⟨h0b, hc0U⟩
                  · exact mem_inter.mpr ⟨h1b, hc1U⟩
                omega
              have := hY1_ge h1x; have := hY0_ge h0b; omega
            · have h0b : c0 ∈ used c A b := (mem_union.mp h0_mem).resolve_left h0x
              have h1b : c1 ∉ used c A b := fun h1b => by
                have h2 : 2 ≤ (used c A b ∩ U).card := by
                  rw [← card_pair hc01]; refine card_le_card fun i hi => ?_
                  rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
                  · exact mem_inter.mpr ⟨h0b, hc0U⟩
                  · exact mem_inter.mpr ⟨h1b, hc1U⟩
                omega
              have := hY0_ge h0x; have := hY1_ge h1b; omega
          · -- P.card ≤ 8! Either some w ∈ Z.erase x0 misses a color in U (⇒ ∑ by_ ≥ 5 ⇒ 18 ≤ 14+8-5=17), or all 3 have U ⊆ used w (⇒ pz w ≤ 1 ⇒ P ≤ 6 < 7)!
            by_cases hex : ∃ w ∈ Z.erase x0, c0 ∉ used c A w ∨ c1 ∉ used c A w
            · obtain ⟨w, hw, hmiss⟩ := hex
              have hdw1 := hother_le1 w hw
              have hdegYw5 : 5 ≤ (nb E w ∩ Y).card := by have := hdeg4 w (mem_erase.mp hw).2; omega
              rw [hby_sum] at hsum_main
              rcases hmiss with h | h
              · have := hY0_ge h; omega
              · have := hY1_ge h; omega
            · push Not at hex
              have hpz_le1 : ∀ w ∈ Z.erase x0, (pz w).card ≤ 1 := by
                intro w hw
                have hwx0 := (mem_erase.mp hw).1; have hwZ := (mem_erase.mp hw).2
                have hcu := (hz_info w hwZ).2.2.2.1 hwx0 |>.2
                have hUsub : U ⊆ used c A w := fun i hi => by
                  rw [hUeq] at hi; rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
                  · exact (hex w hw).1
                  · exact (hex w hw).2
                have hFinter : (used c A w ∩ F).card ≤ 1 := by
                  have hsp := card_sdiff_add_card_inter (used c A w) U
                  have h1 : used c A w \ U = used c A w ∩ F := by
                    ext i; simp only [mem_sdiff, mem_inter, U, mem_univ, true_and, not_not]
                  rw [h1, inter_eq_right.mpr hUsub, hU2] at hsp; omega
                have hle : (pz w).card ≤ (used c A w ∩ F).card := by
                  refine card_le_card_of_injOn Prod.snd ?_ ?_
                  · intro p hp
                    have hpP := (mem_filter.mp (mem_coe.mp hp)).1
                    have hwp := (mem_filter.mp (mem_coe.mp hp)).2
                    exact mem_coe.mpr (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hpP).1, hwp, rfl⟩), (mem_filter.mp hpP).2.1⟩)
                  · intro p1 h1 p2 h2 heq
                    by_contra hne
                    have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
                    exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp h1').1).1 p2 (mem_filter.mp (mem_filter.mp h2').1).1 hne).2 heq)
                      (mem_filter.mp h1').2 (mem_filter.mp h2').2
                omega
              have hP6 : P.card ≤ 6 := by
                rw [hpz_sum, ← add_sum_erase Z _ hx0Z]
                have h0 := (hz_info x0 hx0Z).2.2.2.2 rfl
                have h0' := (hz_info x0 hx0Z).2.1
                have hs : ∑ w ∈ Z.erase x0, (pz w).card ≤ 3 := by
                  calc ∑ w ∈ Z.erase x0, (pz w).card
                      ≤ ∑ _w ∈ Z.erase x0, 1 := sum_le_sum hpz_le1
                    _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hx0Z, hZ4]
                omega
              omega
  · -- Case Z.card = 3: must have x0 ∈ Z, pz = (3, 2, 2), P.card = 7
    have hWZ1 : (W \ Z).card = 1 := by rw [card_sdiff_of_subset hZW, hW4, hZ3]
    have hdeg3 (z : V) (hz : z ∈ Z) : 5 ≤ (nb E z ∩ Y).card + (nb E z ∩ Z).card := by
      have := hdeg_split z hz; omega
    have hx0Z : x0 ∈ Z := by
      by_contra hnot
      have hP6 : P.card ≤ 6 := by
        rw [hpz_sum]
        calc ∑ z ∈ Z, (pz z).card
            ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => by
                have hi := hz_info z hz; have := hi.2.2.2.1 (fun e => hnot (e ▸ hz)); omega
          _ = 6 := by rw [sum_const, smul_eq_mul, hZ3]
      omega
    have hZ2 : (Z.erase x0).card = 2 := by rw [card_erase_of_mem hx0Z, hZ3]
    obtain ⟨z1, z2, hz12, hZ2eq⟩ := card_eq_two.mp hZ2
    have hz1Z : z1 ∈ Z := (mem_erase.mp (hZ2eq ▸ mem_insert_self z1 {z2})).2
    have hz2Z : z2 ∈ Z := (mem_erase.mp (hZ2eq ▸ mem_insert_of_mem (mem_singleton_self z2))).2
    have hz1x0 : z1 ≠ x0 := (mem_erase.mp (hZ2eq ▸ mem_insert_self z1 {z2})).1
    have hz2x0 : z2 ≠ x0 := (mem_erase.mp (hZ2eq ▸ mem_insert_of_mem (mem_singleton_self z2))).1
    have hZeq : Z = {x0, z1, z2} := by
      ext v; constructor
      · intro hv
        by_cases h : v = x0
        · simp [h]
        · have hv' : v ∈ Z.erase x0 := mem_erase.mpr ⟨h, hv⟩
          rw [hZ2eq] at hv'
          rcases (show v = z1 ∨ v = z2 by simpa using hv') with rfl | rfl <;> simp
      · intro hv
        rcases (show v = x0 ∨ v = z1 ∨ v = z2 by simpa using hv) with rfl | rfl | rfl <;> assumption
    have hpz_sum3 : P.card = (pz x0).card + (pz z1).card + (pz z2).card := by
      rw [hpz_sum, hZeq, sum_insert (by simp [hz1x0.symm, hz2x0.symm]), sum_insert (by simp [hz12]), sum_singleton]; omega
    have hpz0_3 : (pz x0).card = 3 := by
      have := (hz_info x0 hx0Z).2.2.2.2 rfl; have := (hz_info x0 hx0Z).2.1
      have := (hz_info z1 hz1Z).2.2.2.1 hz1x0; have := (hz_info z1 hz1Z).2.1
      have := (hz_info z2 hz2Z).2.2.2.1 hz2x0; have := (hz_info z2 hz2Z).2.1; omega
    have hpz1_2 : (pz z1).card = 2 := by
      have := (hz_info z1 hz1Z).2.2.2.1 hz1x0; have := (hz_info z1 hz1Z).2.1
      have := (hz_info z2 hz2Z).2.2.2.1 hz2x0; have := (hz_info z2 hz2Z).2.1; omega
    have hpz2_2 : (pz z2).card = 2 := by
      have := (hz_info z2 hz2Z).2.2.2.1 hz2x0; have := (hz_info z2 hz2Z).2.1; omega
    have hP7 : P.card = 7 := by omega
    -- Every z ∈ Z has (used z ∩ U).card ≤ 1
    have hU_le1 (z : V) (hz : z ∈ Z) : (used c A z ∩ U).card ≤ 1 := by
      have hac_eq : (pz z).card = ac A z := by
        have hz' : z = x0 ∨ z = z1 ∨ z = z2 := by simpa [hZeq] using hz
        rcases hz' with h | h | h
        · rw [h]; have := (hz_info x0 hx0Z).2.2.2.2 rfl; have := (hz_info x0 hx0Z).2.1; omega
        · rw [h]; have := (hz_info z1 hz1Z).2.2.2.1 hz1x0; have := (hz_info z1 hz1Z).2.1; omega
        · rw [h]; have := (hz_info z2 hz2Z).2.2.2.1 hz2x0; have := (hz_info z2 hz2Z).2.1; omega
      have htd1 : td M z ≤ 1 := by
        have hsp := residual_split hA z; have hbd := d_bound hM z; have hrz := (hz_info z hz).2.2.1
        have hz' : z = x0 ∨ z = z1 ∨ z = z2 := by simpa [hZeq] using hz
        rcases hz' with h | h | h
        · rw [h] at hsp hbd hrz hac_eq ⊢; omega
        · rw [h] at hsp hbd hrz hac_eq ⊢; have := huniq z1 hz1x0; omega
        · rw [h] at hsp hbd hrz hac_eq ⊢; have := huniq z2 hz2x0; omega
      have hpz_eq : pz z = ai A z := eq_of_subset_of_card_le
        (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩) (by rw [hac_eq]; exact le_rfl)
      have hsub : used c A z ∩ U ⊆ tc c z := by
        intro i hi; obtain ⟨hiu, hiU⟩ := mem_inter.mp hi
        refine (mem_union.mp hiu).resolve_right fun hipc => ?_
        obtain ⟨p, hpA, hzp, rfl⟩ := mem_pc.mp hipc
        have hpz_m : p ∈ pz z := hpz_eq ▸ mem_filter.mpr ⟨hpA, hzp⟩
        exact (mem_sdiff.mp hiU).2 (mem_filter.mp (mem_filter.mp hpz_m).1).2.1
      exact (card_le_card hsub).trans (by rw [tc_card hc]; exact htd1)
    -- Every z ∈ Z has (nb E z ∩ Y).card + (pz z).card ≤ 7, so (nb E x0 ∩ Y).card ≤ 4, hence (nb E x0 ∩ Z).card ≥ 1
    have hdegYx0_le4 : (nb E x0 ∩ Y).card ≤ 4 := by
      let Py0 := Y.filter fun y => ∃ p ∈ pz x0, p.1 = {y, x0}
      have hdisj : Disjoint (nb E x0 ∩ Y) Py0 := by
        rw [disjoint_left]; intro y hyE hyP
        obtain ⟨p, hpz0, hp1⟩ := (mem_filter.mp hyP).2
        have hpA := (mem_filter.mp (mem_filter.mp hpz0).1).1
        have heE := mem_nb.mp (mem_inter.mp hyE).1
        rw [pair_comm] at heE
        exact (mem_sdiff.mp heE).2 (mem_image.mpr ⟨p, hpA, hp1⟩)
      have hPy0_ge3 : 3 ≤ Py0.card := by
        have hpick : ∀ p ∈ pz x0, ∃ y ∈ Py0, p.1 = {y, x0} := by
          intro p hp
          obtain ⟨hpP, hx0p⟩ := mem_filter.mp hp
          obtain ⟨y, hyY, w, hwW, hp1, _⟩ := hblock p hpP
          have hwx0 : w = x0 := by
            rw [hp1] at hx0p
            exact (show x0 = y ∨ x0 = w by simpa using hx0p).resolve_left (fun e => hzY hx0Z (e ▸ hyY)) |>.symm
          subst hwx0
          exact ⟨y, mem_filter.mpr ⟨hyY, p, hp, hp1⟩, hp1⟩
        choose g hg using hpick
        rw [← hpz0_3]
        refine card_le_card_of_injOn (fun p => if h : p ∈ pz x0 then g p h else x) ?_ ?_
        · intro p hp; have hp' := mem_coe.mp hp; simp only [hp', dite_true]; exact (hg p hp').1
        · intro p1 h1 p2 h2 heq
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
          dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          have h1A := (mem_filter.mp (mem_filter.mp h1').1).1
          have h2A := (mem_filter.mp (mem_filter.mp h2').1).1
          exact (hA.2 p1 h1A p2 h2A hne).1 ((hg p1 h1').2.trans (heq ▸ (hg p2 h2').2.symm))
      have hPy0_sub : Py0 ⊆ Y := filter_subset _ _
      have hle := card_le_card (union_subset (inter_subset_right (s₁ := nb E x0)) hPy0_sub)
      rw [card_union_of_disjoint hdisj, hY7] at hle; omega
    -- Helper: if {u, v} ∈ E for u, v ∈ Z, they miss opposite colors of U
    have hedge_opp {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) (huv : ({u, v} : B) ∈ E) :
        (c0 ∉ used c A u ∧ c1 ∉ used c A v) ∨ (c1 ∉ used c A u ∧ c0 ∉ used c A v) := by
      have hUu := hU_le1 u hu; have hUv := hU_le1 v hv
      have hun := no_add hA hmin huv
      have h0 : c0 ∈ used c A u ∪ used c A v := by rw [hun]; exact mem_univ _
      have h1 : c1 ∈ used c A u ∪ used c A v := by rw [hun]; exact mem_univ _
      by_cases h0u : c0 ∈ used c A u
      · have h1u : c1 ∉ used c A u := fun h1u => by
          have h2 : 2 ≤ (used c A u ∩ U).card := by
            rw [← card_pair hc01]; refine card_le_card fun i hi => ?_
            rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
            · exact mem_inter.mpr ⟨h0u, hc0U⟩
            · exact mem_inter.mpr ⟨h1u, hc1U⟩
          omega
        have h1v : c1 ∈ used c A v := (mem_union.mp h1).resolve_left h1u
        have h0v : c0 ∉ used c A v := fun h0v => by
          have h2 : 2 ≤ (used c A v ∩ U).card := by
            rw [← card_pair hc01]; refine card_le_card fun i hi => ?_
            rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
            · exact mem_inter.mpr ⟨h0v, hc0U⟩
            · exact mem_inter.mpr ⟨h1v, hc1U⟩
          omega
        exact Or.inr ⟨h1u, h0v⟩
      · have h0v : c0 ∈ used c A v := (mem_union.mp h0).resolve_left h0u
        have h1v : c1 ∉ used c A v := fun h1v => by
          have h2 : 2 ≤ (used c A v ∩ U).card := by
            rw [← card_pair hc01]; refine card_le_card fun i hi => ?_
            rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
            · exact mem_inter.mpr ⟨h0v, hc0U⟩
            · exact mem_inter.mpr ⟨h1v, hc1U⟩
          omega
        exact Or.inl ⟨h0u, h1v⟩
    -- Helper: kill a 1-edge Z = {a, b, d} (edge {a, b}, no other edges in Z)
    have kill_one_edge {a b d : V} (hZabd : Z = {a, b, d}) (hab_ne : a ≠ b) (had_ne : a ≠ d) (hbd_ne : b ≠ d)
        (habE : ({a, b} : B) ∈ E) (hadN : ({a, d} : B) ∉ E) (hbdN : ({b, d} : B) ∉ E) : False := by
      have haZ : a ∈ Z := hZabd ▸ by simp
      have hbZ : b ∈ Z := hZabd ▸ by simp
      have hdZ : d ∈ Z := hZabd ▸ by simp
      have hda1 : (nb E a ∩ Z).card = 1 := by
        have heq : nb E a ∩ Z = {b} := by
          ext v; simp only [mem_inter, mem_nb, mem_singleton]
          constructor
          · rintro ⟨hvE, hvZ⟩; rw [hZabd] at hvZ
            rcases (show v = a ∨ v = b ∨ v = d by simpa using hvZ) with rfl | rfl | rfl
            · exact ((mem_pair_ne (mem_sdiff.mp hvE).1) rfl).elim
            · rfl
            · exact (hadN hvE).elim
          · rintro rfl; exact ⟨habE, hbZ⟩
        rw [heq, card_singleton]
      have hdb1 : (nb E b ∩ Z).card = 1 := by
        have heq : nb E b ∩ Z = {a} := by
          ext v; simp only [mem_inter, mem_nb, mem_singleton]
          constructor
          · rintro ⟨hvE, hvZ⟩; rw [hZabd] at hvZ
            rcases (show v = a ∨ v = b ∨ v = d by simpa using hvZ) with rfl | rfl | rfl
            · rfl
            · exact ((mem_pair_ne (mem_sdiff.mp hvE).1) rfl).elim
            · exact (hbdN hvE).elim
          · rintro rfl; exact ⟨by rwa [pair_comm], haZ⟩
        rw [heq, card_singleton]
      have hdd0 : (nb E d ∩ Z).card = 0 := by
        apply card_eq_zero.mpr; rw [eq_empty_iff_forall_notMem]; intro v hv
        have hvE := mem_nb.mp (mem_inter.mp hv).1; have hvZ := (mem_inter.mp hv).2
        rw [hZabd] at hvZ
        rcases (show v = a ∨ v = b ∨ v = d by simpa using hvZ) with rfl | rfl | rfl
        · exact hadN (by rwa [pair_comm])
        · exact hbdN (by rwa [pair_comm])
        · exact mem_pair_ne (mem_sdiff.mp hvE).1 rfl
      have hYa4 : 4 ≤ (nb E a ∩ Y).card := by have := hdeg3 a haZ; omega
      have hYb4 : 4 ≤ (nb E b ∩ Y).card := by have := hdeg3 b hbZ; omega
      have hYd5 : 5 ≤ (nb E d ∩ Y).card := by have := hdeg3 d hdZ; omega
      have hsumZ : ∑ z ∈ Z, (nb E z ∩ Y).card =
          (nb E a ∩ Y).card + (nb E b ∩ Y).card + (nb E d ∩ Y).card := by
        rw [hZabd, sum_insert (by simp [hab_ne, had_ne]), sum_insert (by simp [hbd_ne]), sum_singleton]; omega
      have hUd := hU_le1 d hdZ
      have hd_miss : c0 ∉ used c A d ∨ c1 ∉ used c A d := by
        by_contra hno; push Not at hno
        have h2 : 2 ≤ (used c A d ∩ U).card := by
          rw [← card_pair hc01]; refine card_le_card fun i hi => ?_
          rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
          · exact mem_inter.mpr ⟨hno.1, hc0U⟩
          · exact mem_inter.mpr ⟨hno.2, hc1U⟩
        omega
      rw [hby_sum, hsumZ] at hsum_main
      rcases hedge_opp haZ hbZ habE with ⟨h0a, h1b⟩ | ⟨h1a, h0b⟩
      · rcases hd_miss with h0d | h1d
        · have := hY0_ge h0d; have := hY1_ge h1b; omega
        · have := hY0_ge h0a; have := hY1_ge h1d; omega
      · rcases hd_miss with h0d | h1d
        · have := hY0_ge h0d; have := hY1_ge h1a; omega
        · have := hY0_ge h0b; have := hY1_ge h1d; omega
    -- Helper: kill a 2-edge path u - m - v in Z = {u, m, v}
    have kill_path {u m v : V} (hZumv : Z = {u, m, v}) (hum : u ≠ m) (huv : u ≠ v) (hmv : m ≠ v)
        (humE : ({u, m} : B) ∈ E) (hmvE : ({m, v} : B) ∈ E) : False := by
      have huZ : u ∈ Z := hZumv ▸ by simp
      have hmZ : m ∈ Z := hZumv ▸ by simp
      have hvZ : v ∈ Z := hZumv ▸ by simp
      have huvN : ({u, v} : B) ∉ E := fun h =>
        s6_triangle_free hM hx0_pd huniq hc hA hmin
          (hz_info u huZ).2.2.1 (hz_info m hmZ).2.2.1 (hz_info v hvZ).2.2.1 humE h hmvE
      have hdu1 : (nb E u ∩ Z).card = 1 := by
        have heq : nb E u ∩ Z = {m} := by
          ext w; simp only [mem_inter, mem_nb, mem_singleton]
          constructor
          · rintro ⟨hwE, hwZ⟩; rw [hZumv] at hwZ
            rcases (show w = u ∨ w = m ∨ w = v by simpa using hwZ) with rfl | rfl | rfl
            · exact (mem_pair_ne (mem_sdiff.mp hwE).1 rfl).elim
            · rfl
            · exact (huvN hwE).elim
          · rintro rfl; exact ⟨humE, hmZ⟩
        rw [heq, card_singleton]
      have hdv1 : (nb E v ∩ Z).card = 1 := by
        have heq : nb E v ∩ Z = {m} := by
          ext w; simp only [mem_inter, mem_nb, mem_singleton]
          constructor
          · rintro ⟨hwE, hwZ⟩; rw [hZumv] at hwZ
            rcases (show w = u ∨ w = m ∨ w = v by simpa using hwZ) with rfl | rfl | rfl
            · exact (huvN (by rwa [pair_comm])).elim
            · rfl
            · exact (mem_pair_ne (mem_sdiff.mp hwE).1 rfl).elim
          · rintro rfl; exact ⟨by rwa [pair_comm], hmZ⟩
        rw [heq, card_singleton]
      have hdm2 : (nb E m ∩ Z).card = 2 := by
        have heq : nb E m ∩ Z = {u, v} := by
          ext w; simp only [mem_inter, mem_nb, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hwE, hwZ⟩; rw [hZumv] at hwZ
            rcases (show w = u ∨ w = m ∨ w = v by simpa using hwZ) with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (mem_pair_ne (mem_sdiff.mp hwE).1 rfl).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨by rwa [pair_comm], huZ⟩
            · exact ⟨hmvE, hvZ⟩
        rw [heq, card_pair huv]
      have hYu4 : 4 ≤ (nb E u ∩ Y).card := by have := hdeg3 u huZ; omega
      have hYv4 : 4 ≤ (nb E v ∩ Y).card := by have := hdeg3 v hvZ; omega
      have hYm3 : 3 ≤ (nb E m ∩ Y).card := by have := hdeg3 m hmZ; omega
      -- Opposite U-colors between m and {u, v} ⇒ nb E m ∩ Y disjoint from nb E u ∩ Y and nb E v ∩ Y!
      have hdisj_mu : Disjoint (nb E m ∩ Y) (nb E u ∩ Y) := by
        rw [disjoint_left]; intro y hym hyu
        have hby2 : by_ y = 2 := by
          rcases hedge_opp hmZ huZ (by rwa [pair_comm]) with ⟨h0m, h1u⟩ | ⟨h1m, h0u⟩
          · have hc0y : c0 ∈ used c A y := by
              have hm' : c0 ∈ used c A m ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hym).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h0m
            have hc1y : c1 ∈ used c A y := by
              have hm' : c1 ∈ used c A u ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hyu).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h1u
            have hsub : U ⊆ used c A y ∩ U := fun i hi => by
              rw [hUeq] at hi; rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
              · exact mem_inter.mpr ⟨hc0y, hc0U⟩
              · exact mem_inter.mpr ⟨hc1y, hc1U⟩
            have h1 := card_le_card hsub; have h2 := card_le_card (inter_subset_right (s₁ := used c A y) (s₂ := U))
            rw [hU2] at h1 h2; exact le_antisymm h2 h1
          · have hc1y : c1 ∈ used c A y := by
              have hm' : c1 ∈ used c A m ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hym).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h1m
            have hc0y : c0 ∈ used c A y := by
              have hm' : c0 ∈ used c A u ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hyu).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h0u
            have hsub : U ⊆ used c A y ∩ U := fun i hi => by
              rw [hUeq] at hi; rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
              · exact mem_inter.mpr ⟨hc0y, hc0U⟩
              · exact mem_inter.mpr ⟨hc1y, hc1U⟩
            have h1 := card_le_card hsub; have h2 := card_le_card (inter_subset_right (s₁ := used c A y) (s₂ := U))
            rw [hU2] at h1 h2; exact le_antisymm h2 h1
        have hdeg2 : 2 ≤ (nb E y ∩ Z).card := by
          rw [← card_pair hum]
          refine card_le_card fun w hw => ?_
          rcases (show w = u ∨ w = m by simpa using hw) with rfl | rfl
          · exact mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp (mem_inter.mp hyu).1), huZ⟩
          · exact mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp (mem_inter.mp hym).1), hmZ⟩
        have hb := hy_bound y (mem_inter.mp hym).2
        omega
      have hdisj_mv : Disjoint (nb E m ∩ Y) (nb E v ∩ Y) := by
        rw [disjoint_left]; intro y hym hyv
        have hby2 : by_ y = 2 := by
          rcases hedge_opp hmZ hvZ hmvE with ⟨h0m, h1v⟩ | ⟨h1m, h0v⟩
          · have hc0y : c0 ∈ used c A y := by
              have hm' : c0 ∈ used c A m ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hym).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h0m
            have hc1y : c1 ∈ used c A y := by
              have hm' : c1 ∈ used c A v ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hyv).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h1v
            have hsub : U ⊆ used c A y ∩ U := fun i hi => by
              rw [hUeq] at hi; rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
              · exact mem_inter.mpr ⟨hc0y, hc0U⟩
              · exact mem_inter.mpr ⟨hc1y, hc1U⟩
            have h1 := card_le_card hsub; have h2 := card_le_card (inter_subset_right (s₁ := used c A y) (s₂ := U))
            rw [hU2] at h1 h2; exact le_antisymm h2 h1
          · have hc1y : c1 ∈ used c A y := by
              have hm' : c1 ∈ used c A m ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hym).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h1m
            have hc0y : c0 ∈ used c A y := by
              have hm' : c0 ∈ used c A v ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hyv).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h0v
            have hsub : U ⊆ used c A y ∩ U := fun i hi => by
              rw [hUeq] at hi; rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
              · exact mem_inter.mpr ⟨hc0y, hc0U⟩
              · exact mem_inter.mpr ⟨hc1y, hc1U⟩
            have h1 := card_le_card hsub; have h2 := card_le_card (inter_subset_right (s₁ := used c A y) (s₂ := U))
            rw [hU2] at h1 h2; exact le_antisymm h2 h1
        have hdeg2 : 2 ≤ (nb E y ∩ Z).card := by
          rw [← card_pair hmv]
          refine card_le_card fun w hw => ?_
          rcases (show w = m ∨ w = v by simpa using hw) with rfl | rfl
          · exact mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp (mem_inter.mp hym).1), hmZ⟩
          · exact mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp (mem_inter.mp hyv).1), hvZ⟩
        have hb := hy_bound y (mem_inter.mp hym).2
        omega
      let S4 := Y \ (nb E m ∩ Y)
      have hu_sub : nb E u ∩ Y ⊆ S4 := fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun h => disjoint_left.mp hdisj_mu h hy⟩
      have hv_sub : nb E v ∩ Y ⊆ S4 := fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun h => disjoint_left.mp hdisj_mv h hy⟩
      have hS4_card : S4.card = 4 := by
        have h1 := card_sdiff_add_card_inter Y (nb E m ∩ Y)
        rw [inter_eq_right.mpr inter_subset_right, hY7] at h1
        change S4.card + (nb E m ∩ Y).card = 7 at h1
        have h2 := card_le_card hu_sub; omega
      have hu_eq : nb E u ∩ Y = S4 := eq_of_subset_of_card_le hu_sub (by omega)
      have hv_eq : nb E v ∩ Y = S4 := eq_of_subset_of_card_le hv_sub (by omega)
      -- Every y ∈ S4 has ay y ≥ 1 and every p ∈ P with y ∈ p.1 must be in pz m!
      have hS4_ay : ∀ y ∈ S4, 1 ≤ ay y := by
        intro y hyS4
        have hyY : y ∈ Y := (mem_sdiff.mp hyS4).1
        have hyu : y ∈ nb E u ∩ Y := hu_eq ▸ hyS4
        have hyv : y ∈ nb E v ∩ Y := hv_eq ▸ hyS4
        have hdeg2 : 2 ≤ (nb E y ∩ Z).card := by
          rw [← card_pair huv]; refine card_le_card fun w hw => ?_
          rcases (show w = u ∨ w = v by simpa using hw) with rfl | rfl
          · exact mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp (mem_inter.mp hyu).1), huZ⟩
          · exact mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp (mem_inter.mp hyv).1), hvZ⟩
        have hby1 : 1 ≤ by_ y := by
          rcases hedge_opp hmZ huZ (by rwa [pair_comm]) with ⟨_, h1u⟩ | ⟨_, h0u⟩
          · have hc1y : c1 ∈ used c A y := by
              have hm' : c1 ∈ used c A u ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hyu).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h1u
            exact card_pos.mpr ⟨c1, mem_inter.mpr ⟨hc1y, hc1U⟩⟩
          · have hc0y : c0 ∈ used c A y := by
              have hm' : c0 ∈ used c A u ∪ used c A y := by rw [no_add hA hmin (mem_nb.mp (mem_inter.mp hyu).1)]; exact mem_univ _
              exact (mem_union.mp hm').resolve_left h0u
            exact card_pos.mpr ⟨c0, mem_inter.mpr ⟨hc0y, hc0U⟩⟩
        have hb := (hy_bound y hyY).1
        omega
      have hS4_in_pzm : (S4.biUnion fun y => P.filter fun p => y ∈ p.1) ⊆ pz m := by
        intro p hp
        obtain ⟨y, hyS4, hpf⟩ := mem_biUnion.mp hp
        obtain ⟨hpP, hyp⟩ := mem_filter.mp hpf
        obtain ⟨z, ⟨hzZ, hzp⟩, _⟩ := hpz_mem hpP
        have hp1 : p.1 = {y, z} := by
          obtain ⟨y', hy', w, hwW, he, _⟩ := hblock p hpP
          have hzY' := hzY hzZ
          have hwY' : w ∉ Y := fun h => (mem_sdiff.mp hwW).2 (mem_insert_of_mem h)
          have hyy' : y = y' := by rw [he] at hyp; exact (show y = y' ∨ y = w by simpa using hyp).resolve_right (fun e => hwY' (e ▸ (mem_sdiff.mp hyS4).1))
          have hzw : z = w := by rw [he] at hzp; exact (show z = y' ∨ z = w by simpa using hzp).resolve_left (fun e => hzY' (e ▸ hy'))
          rw [he, hyy', hzw]
        rw [hZumv] at hzZ
        rcases (show z = u ∨ z = m ∨ z = v by simpa using hzZ) with rfl | rfl | rfl
        · exfalso; have hyu := mem_nb.mp (mem_inter.mp (hu_eq ▸ hyS4)).1
          rw [pair_comm] at hyu
          exact (mem_sdiff.mp hyu).2 (mem_image.mpr ⟨p, (mem_filter.mp hpP).1, hp1⟩)
        · exact mem_filter.mpr ⟨hpP, hzp⟩
        · exfalso; have hyv := mem_nb.mp (mem_inter.mp (hv_eq ▸ hyS4)).1
          rw [pair_comm] at hyv
          exact (mem_sdiff.mp hyv).2 (mem_image.mpr ⟨p, (mem_filter.mp hpP).1, hp1⟩)
      have hcard_bi : (S4.biUnion fun y => P.filter fun p => y ∈ p.1).card = ∑ y ∈ S4, ay y := by
        refine card_biUnion fun a ha b hb hab => ?_
        change Disjoint _ _; rw [disjoint_left]; intro p hpa hpb
        obtain ⟨_, _, hu⟩ := hpy_mem (mem_filter.mp hpa).1
        exact hab ((hu a ⟨(mem_sdiff.mp ha).1, (mem_filter.mp hpa).2⟩).trans
          (hu b ⟨(mem_sdiff.mp hb).1, (mem_filter.mp hpb).2⟩).symm)
      have h4le : 4 ≤ (pz m).card := by
        calc 4 = ∑ _y ∈ S4, 1 := by rw [sum_const, smul_eq_mul, mul_one, hS4_card]
          _ ≤ ∑ y ∈ S4, ay y := sum_le_sum hS4_ay
          _ = (S4.biUnion fun y => P.filter fun p => y ∈ p.1).card := hcard_bi.symm
          _ ≤ (pz m).card := card_le_card hS4_in_pzm
      have hpzm_le3 : (pz m).card ≤ 3 := by
        have hi := hz_info m hmZ
        by_cases hmx : m = x0
        · have := hi.2.2.2.2 hmx; omega
        · have := hi.2.2.2.1 hmx; omega
      omega
    -- Now dispatch the edge structure on Z = {x0, z1, z2}!
    have hdx0_pos : 1 ≤ (nb E x0 ∩ Z).card := by have := hdeg3 x0 hx0Z; omega
    by_cases he01 : ({x0, z1} : B) ∈ E
    · by_cases he02 : ({x0, z2} : B) ∈ E
      · exact kill_path (by rw [hZeq]; ext w; simp [or_left_comm]) hz1x0 hz12 hz2x0.symm (by rwa [pair_comm]) he02
      · by_cases he12 : ({z1, z2} : B) ∈ E
        · exact kill_path hZeq hz1x0.symm hz2x0.symm hz12 he01 he12
        · exact kill_one_edge hZeq hz1x0.symm hz2x0.symm hz12 he01 he02 he12
    · have he02 : ({x0, z2} : B) ∈ E := by
        obtain ⟨w, hw⟩ := card_pos.mp hdx0_pos
        have hwE := mem_nb.mp (mem_inter.mp hw).1; have hwZ := (mem_inter.mp hw).2
        rw [hZeq] at hwZ
        rcases (show w = x0 ∨ w = z1 ∨ w = z2 by simpa using hwZ) with rfl | rfl | rfl
        · exact (mem_pair_ne (mem_sdiff.mp hwE).1 rfl).elim
        · exact (he01 hwE).elim
        · exact hwE
      by_cases he12 : ({z1, z2} : B) ∈ E
      · exact kill_path (by rw [hZeq]; ext w; simp [or_comm]) hz2x0.symm hz1x0.symm hz12.symm he02 (by rwa [pair_comm])
      · exact kill_one_edge (by rw [hZeq]; ext w; simp [or_comm]) hz2x0.symm hz1x0.symm hz12.symm he02 he01 (by rwa [pair_comm])

private lemma rdeg_le_six_all {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpair : ∀ i, csz c i ≤ 2)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (v : V) : rdeg M A v ≤ 6 := by
  by_cases hv : v = x0
  · subst v
    by_contra! hgt
    have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
    have h10 := rdeg_add_used_le_of_pd hM hc hA hx0_pd.le (by omega)
    have hFge3 : 3 ≤ ((univ : Finset I) \ used c A x0).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨F, hFsub, hF3⟩ := exists_subset_card_eq hFge3
    have hYge7 : 7 ≤ (nb (remaining M A) x0).card := by
      rw [nb_card hrem2]; change 7 ≤ rdeg M A x0; omega
    obtain ⟨Y', hY'sub, hY'7⟩ := exists_subset_card_eq hYge7
    have hcov16 := pair_cov_le_16 hL hM hpair hY'7 hF3
    have htot : (∑ i ∈ F, (Y' \ cover c i).card) + (∑ i ∈ F, (Y' ∩ cover c i).card) = 21 := by
      rw [← sum_add_distrib]
      calc ∑ i ∈ F, ((Y' \ cover c i).card + (Y' ∩ cover c i).card)
          = ∑ _i ∈ F, 7 := sum_congr rfl fun i _ => by rw [card_sdiff_add_card_inter, hY'7]
        _ = 21 := by rw [sum_const, smul_eq_mul, hF3]
    have hpos : 0 < ∑ i ∈ F, (Y' \ cover c i).card := by omega
    obtain ⟨i, hiF, hne⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hyY', hynot⟩ := mem_sdiff.mp hy
    have hexy : ({x0, y} : B) ∈ remaining M A := mem_nb.mp (hY'sub hyY')
    have hix0 : i ∉ used c A x0 := (mem_sdiff.mp (hFsub hiF)).2
    have hm : i ∈ used c A x0 ∪ used c A y := by rw [no_add hA hmin hexy]; exact mem_univ _
    have hyu := (mem_union.mp hm).resolve_left hix0
    have hypc := (mem_union.mp hyu).resolve_left (fun ht => hynot (mem_cover_iff.mpr ht))
    obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hypc
    obtain ⟨w, hwy, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp' : (({y, w} : B), i) ∈ A := by simpa [← hpe, ← hpi] using hpA
    obtain ⟨hx0w, hrw_ge⟩ := swap_rdeg_ge hA hmin hexy hp' hix0
    have hrw_le : rdeg M A w ≤ 6 := rdeg_le_six_ne hL hM hx0_pd huniq hc hpair hA hmin hx0w.symm
    have hrx0_7 : rdeg M A x0 = 7 := by omega
    have hrw_6 : rdeg M A w = 6 := by omega
    have hx0y := mem_pair_ne (mem_sdiff.mp hexy).1
    obtain ⟨hD, hDx0, hDw, hrest⟩ := swap_rdeg hA hx0y hx0w hwy.symm hp' hix0 hexy
    let D := insert (({x0, y} : B), i) (A.erase (({y, w} : B), i))
    have hDphi : phi M D = phi M A := by
      have h := phi_swap_eq hx0w hrest
      change phi M D + rdeg M A x0 * rdeg M A x0 + rdeg M A w * rdeg M A w =
        phi M A + rdeg M D x0 * rdeg M D x0 + rdeg M D w * rdeg M D w at h
      change rdeg M D x0 + 1 = rdeg M A x0 at hDx0
      change rdeg M D w = rdeg M A w + 1 at hDw
      rw [hrx0_7, hrw_6] at h
      rw [hrx0_7] at hDx0
      rw [hrw_6] at hDw
      have h1 : rdeg M D x0 = 6 := by omega
      have h2 : rdeg M D w = 7 := by omega
      rw [h1, h2] at h
      omega
    have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => hDphi.symm ▸ hmin E hE
    have hDw_le : rdeg M D w ≤ 6 := rdeg_le_six_ne hL hM hx0_pd huniq hc hpair hD hminD hx0w.symm
    change rdeg M D w = rdeg M A w + 1 at hDw
    omega
  · exact rdeg_le_six_ne hL hM hx0_pd huniq hc hpair hA hmin hv

-- ============================================================
-- Section 5: Forest property of S_6
-- ============================================================

set_option maxHeartbeats 1200000 in
private lemma no_tight_six_edge_avoid_x0 {L M : S} (hM : QuadCore L M)
    {x0 : V} (_hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hmax0 : ∀ D, Valid c D → phi M D = phi M A → rdeg M D x0 ≤ rdeg M A x0)
    (_hle6 : ∀ D, Valid c D → phi M D = phi M A → ∀ v, rdeg M D v ≤ 6)
    {a0 b0 : V} (ha0x : a0 ≠ x0) (hb0x : b0 ≠ x0)
    (he0 : ({a0, b0} : B) ∈ remaining M A)
    (ha6 : rdeg M A a0 = 6) (hb6 : rdeg M A b0 = 6)
    (hno_hit : rdeg M A x0 ≤ 5 ∨
      (¬ (used c A a0 ⊆ used c A x0) ∧ ¬ (used c A b0 ⊆ used c A x0))) : False := by
  have h9a := rdeg_add_used_le_of_pd hM hc hA (huniq a0 ha0x) (by omega)
  have h9b := rdeg_add_used_le_of_pd hM hc hA (huniq b0 hb0x) (by omega)
  have h6ab := no_add_gt hA hmin he0
  let P0 := used c A a0
  let P1 := used c A b0
  have hP0c : P0.card = 3 := by change (used c A a0).card = 3; omega
  have hP1c : P1.card = 3 := by change (used c A b0).card = 3; omega
  have hdisj01 : Disjoint P0 P1 := by
    have hci := card_union_add_card_inter P0 P1
    rw [no_add hA hmin he0, card_univ, Fintype.card_fin] at hci
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hab0 : a0 ≠ b0 := mem_pair_ne (mem_sdiff.mp he0).1
  have hstep_tight {D : Assign} (hD : Valid c D) (hDphi : phi M D = phi M A)
      {u v : V} (hvx0 : v ≠ x0) (hx0_not_changed : rdeg M D x0 = rdeg M A x0 ∧ used c D x0 = used c A x0)
      (huvE : ({u, v} : B) ∈ remaining M D)
      (hru : rdeg M D u = 6) (hrv : rdeg M D v = 6)
      (Pa Pb : Finset I) (hPa : used c D v = Pa) (hPb : used c D u = Pb)
      (hpairP : (Pa = P1 ∧ Pb = P0) ∨ (Pa = P0 ∧ Pb = P1))
      (hdisj : Disjoint Pa Pb) (hPbc : Pb.card = 3) :
      ∃ w i, w ≠ x0 ∧ (({v, w} : B), i) ∈ D ∧ i ∈ Pa ∧ i ∉ Pb ∧ w ≠ u ∧ w ≠ v ∧
        rdeg M D w = 5 ∧ used c D w = insert i Pb ∧
        let D' := insert (({u, v} : B), i) (D.erase (({v, w} : B), i))
        Valid c D' ∧ phi M D' = phi M A ∧
        ({v, w} : B) ∈ remaining M D' ∧
        rdeg M D' u = 5 ∧ rdeg M D' v = 6 ∧ rdeg M D' w = 6 ∧
        used c D' v = Pa ∧ used c D' w = Pb ∧ used c D' u = insert i Pb ∧
        (∀ z, z ≠ u → z ≠ w → rdeg M D' z = rdeg M D z) ∧
        (∀ z, z ≠ u → z ≠ w → used c D' z = used c D z) := by
    have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => hDphi.symm ▸ hmin E hE
    have hav_pos : 0 < ac D v := by
      have hsp := residual_split hD v
      have hbv := d_bound hM v
      have huv3 : (used c D v).card = 3 := by
        have h9 := rdeg_add_used_le_of_pd hM hc hD (huniq v hvx0) (by omega)
        have h6 := no_add_gt hD hminD huvE
        rw [hPb, hPbc] at h6; omega
      rw [used_card hc hD] at huv3
      omega
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (ai D v).card from hav_pos)
    obtain ⟨hpD, hvp⟩ := mem_filter.mp hp
    obtain ⟨w, hwv, hpe⟩ := ends (pair2 (hD.1 p hpD).1) hvp
    have hvwD : (({v, w} : B), p.2) ∈ D := by simpa [← hpe] using hpD
    have hiPa : p.2 ∈ Pa := hPa ▸ mem_union_right _ (mem_pc.mpr ⟨_, hvwD, by simp, rfl⟩)
    have hiPb : p.2 ∉ Pb := disjoint_left.mp hdisj hiPa
    have hwu : w ≠ u := fun h => by
      subst h; exact (mem_sdiff.mp huvE).2 (mem_image.mpr ⟨_, hvwD, pair_comm _ _⟩)
    have hPbw : Pb ⊆ used c D w := by
      intro j hj
      have hun := recolor_used_univ hD hminD huvE hvwD (hPb.symm ▸ hiPb)
      have hm : j ∈ used c D v ∪ used c D w := by rw [hun]; exact mem_univ j
      exact (mem_union.mp hm).resolve_left (hPa.symm ▸ disjoint_right.mp hdisj hj)
    have hiw : p.2 ∈ used c D w := mem_union_right _ (mem_pc.mpr ⟨_, hvwD, by simp, rfl⟩)
    have hsubw : insert p.2 Pb ⊆ used c D w := insert_subset_iff.mpr ⟨hiw, hPbw⟩
    have h4w : 4 ≤ (used c D w).card := by
      have h := card_le_card hsubw; rw [card_insert_of_notMem hiPb, hPbc] at h; exact h
    obtain ⟨_, hrw_ge⟩ := swap_rdeg_ge hD hminD huvE hvwD (hPb.symm ▸ hiPb)
    have huv : u ≠ v := mem_pair_ne (mem_sdiff.mp huvE).1
    have hwx0 : w ≠ x0 := by
      intro heq; subst w
      rcases hno_hit with hr5 | ⟨hn0, hn1⟩
      · have hrw5 : rdeg M D x0 = 5 := by omega
        let D1 := insert (({u, v} : B), p.2) (D.erase (({v, x0} : B), p.2))
        obtain ⟨hD1, hD1u, hD1w, hD1r⟩ := swap_rdeg hD huv hwu.symm hwv.symm hvwD (hPb.symm ▸ hiPb) huvE
        have hD1phi : phi M D1 = phi M A := by
          have h := phi_swap_eq hwu.symm hD1r
          change phi M D1 + rdeg M D u * rdeg M D u + rdeg M D x0 * rdeg M D x0 =
            phi M D + rdeg M D1 u * rdeg M D1 u + rdeg M D1 x0 * rdeg M D1 x0 at h
          change rdeg M D1 u + 1 = rdeg M D u at hD1u
          change rdeg M D1 x0 = rdeg M D x0 + 1 at hD1w
          rw [hru, hrw5] at h
          rw [hru] at hD1u
          rw [hrw5] at hD1w
          have h1 : rdeg M D1 u = 5 := by omega
          have h2 : rdeg M D1 x0 = 6 := by omega
          rw [h1, h2] at h
          omega
        have hmx := hmax0 D1 hD1 hD1phi
        change rdeg M D1 x0 = rdeg M D x0 + 1 at hD1w
        omega
      · rw [hx0_not_changed.2] at hPbw
        rcases hpairP with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hn0 hPbw
        · exact hn1 hPbw
    have h9w := rdeg_add_used_le_of_pd hM hc hD (huniq w hwx0) (by omega)
    have hrw5 : rdeg M D w = 5 := by omega
    have huw4 : (used c D w).card = 4 := by omega
    have husedw : used c D w = insert p.2 Pb :=
      (eq_of_subset_of_card_le hsubw (by rw [card_insert_of_notMem hiPb, hPbc, huw4])).symm
    let D' := insert (({u, v} : B), p.2) (D.erase (({v, w} : B), p.2))
    obtain ⟨hD', hD'u, hD'w, hD'r⟩ := swap_rdeg hD huv hwu.symm hwv.symm hvwD (hPb.symm ▸ hiPb) huvE
    change Valid c D' at hD'
    change rdeg M D' u + 1 = rdeg M D u at hD'u
    change rdeg M D' w = rdeg M D w + 1 at hD'w
    change ∀ z, z ≠ u → z ≠ w → rdeg M D' z = rdeg M D z at hD'r
    have hD'phi : phi M D' = phi M A := by
      have h := phi_swap_eq hwu.symm hD'r
      have h5 : rdeg M D' u = 5 := by omega
      have h6 : rdeg M D' w = 6 := by omega
      rw [hru, hrw5, h5, h6] at h
      omega
    have hrem_vw : ({v, w} : B) ∈ remaining M D' := by
      refine mem_sdiff.mpr ⟨(hD.1 _ hvwD).1, fun h => ?_⟩
      obtain ⟨q, hq, hqe⟩ := mem_image.mp h
      rcases mem_insert.mp hq with rfl | hq
      · change ({u, v} : B) = {v, w} at hqe
        have hwm : w ∈ ({u, v} : B) := hqe ▸ (by simp : w ∈ ({v, w} : B))
        exact (show w = u ∨ w = v by simpa using hwm).elim hwu hwv
      · exact fresh_erase hD hvwD (mem_image.mpr ⟨q, hq, hqe⟩)
    have hused_other : ∀ z, z ≠ u → z ≠ w → used c D' z = used c D z := by
      intro z hzu hzw
      ext j; simp only [used, mem_union, mem_pc]
      constructor
      · rintro (ht | ⟨q, hq, hzq, hqj⟩)
        · exact Or.inl ht
        · rcases mem_insert.mp hq with rfl | hq
          · have hzv : z = v := (show z = u ∨ z = v by simpa using hzq).resolve_left hzu
            subst z; exact Or.inr ⟨_, hvwD, by simp, hqj⟩
          · exact Or.inr ⟨q, erase_subset _ _ hq, hzq, hqj⟩
      · rintro (ht | ⟨q, hq, hzq, hqj⟩)
        · exact Or.inl ht
        · by_cases hqeq : q = (({v, w} : B), p.2)
          · subst q
            have hzv : z = v := (show z = v ∨ z = w by simpa using hzq).resolve_right hzw
            subst z; exact Or.inr ⟨_, mem_insert_self _ _, by simp, hqj⟩
          · exact Or.inr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨hqeq, hq⟩), hzq, hqj⟩
    have hused_v' : used c D' v = Pa := (hused_other v huv.symm hwv.symm).trans hPa
    have hused_u' : used c D' u = insert p.2 Pb := by
      ext j; simp only [used, mem_union, mem_pc, mem_insert]
      constructor
      · rintro (ht | ⟨q, hq, huq, hqj⟩)
        · exact Or.inr (hPb ▸ mem_union_left _ ht)
        · rcases mem_insert.mp hq with rfl | hq
          · exact Or.inl hqj.symm
          · exact Or.inr (hPb ▸ mem_union_right _ (mem_pc.mpr ⟨q, erase_subset _ _ hq, huq, hqj⟩))
      · rintro (rfl | hj)
        · exact Or.inr ⟨_, mem_insert_self _ _, by simp, rfl⟩
        · rw [← hPb] at hj
          rcases mem_union.mp hj with ht | hp'
          · exact Or.inl ht
          · obtain ⟨q, hq, huq, hqj⟩ := mem_pc.mp hp'
            have hqne : q ≠ (({v, w} : B), p.2) := fun eq => by
              subst eq; exact (show u = v ∨ u = w by simpa using huq).elim huv hwu.symm
            exact Or.inr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨hqne, hq⟩), huq, hqj⟩
    have hused_w' : used c D' w = Pb := by
      have hsub : used c D' w ⊆ Pb := by
        intro j hj
        have hjw : j ∈ used c D w := by
          rcases mem_union.mp hj with ht | hp'
          · exact mem_union_left _ ht
          · obtain ⟨q, hq, hwq, hqj⟩ := mem_pc.mp hp'
            rcases mem_insert.mp hq with rfl | hq
            · exact ((show w = u ∨ w = v by simpa using hwq).elim hwu hwv).elim
            · exact mem_union_right _ (mem_pc.mpr ⟨q, erase_subset _ _ hq, hwq, hqj⟩)
        rw [husedw, mem_insert] at hjw
        rcases hjw with rfl | hjPb
        · exfalso
          rcases mem_union.mp hj with ht | hp'
          · exact erase_free hD hvwD (by simp) (mem_union_left _ ht)
          · obtain ⟨q, hq, hwq, hqj⟩ := mem_pc.mp hp'
            rcases mem_insert.mp hq with rfl | hq
            · exact ((show w = u ∨ w = v by simpa using hwq).elim hwu hwv).elim
            · exact erase_free hD hvwD (by simp) (mem_union_right _ (mem_pc.mpr ⟨q, hq, hwq, hqj⟩))
        · exact hjPb
      have hD'acw : ac D' w + 1 = ac D w := by
        have h1 := residual_split hD' w; have h2 := residual_split hD w; omega
      have hD'uw3 : (used c D' w).card = 3 := by
        rw [used_card hc hD']; rw [used_card hc hD] at huw4; omega
      exact eq_of_subset_of_card_le hsub (by rw [hPbc, hD'uw3])
    exact ⟨w, p.2, hwx0, hvwD, hiPa, hiPb, hwu, hwv, hrw5, husedw, hD', hD'phi, hrem_vw,
      by change rdeg M D' u = 5; omega, (hD'r v huv.symm hwv.symm).trans hrv,
      by change rdeg M D' w = 6; omega,
      hused_v', hused_w', hused_u', hD'r, hused_other⟩
  let Inv (k : ℕ) : Prop :=
    ∃ (D : Assign) (u v : V) (S : B) (Pa Pb : Finset I),
      Valid c D ∧ phi M D = phi M A ∧
      u ≠ x0 ∧ v ≠ x0 ∧ x0 ∉ S ∧
      rdeg M D x0 = rdeg M A x0 ∧ used c D x0 = used c A x0 ∧
      ({u, v} : B) ∈ remaining M D ∧
      rdeg M D u = 6 ∧ rdeg M D v = 6 ∧
      used c D v = Pa ∧ used c D u = Pb ∧
      ((Pa = P1 ∧ Pb = P0) ∨ (Pa = P0 ∧ Pb = P1)) ∧
      Disjoint Pa Pb ∧ Pa.card = 3 ∧ Pb.card = 3 ∧
      S.card = k + 2 ∧ u ∈ S ∧ v ∈ S ∧
      ∀ s ∈ S, s ≠ u → s ≠ v →
        ∃ j z, z ∈ S ∧ z ≠ v ∧ (({s, z} : B), j) ∈ D ∧
          ((j ∈ Pa ∧ used c D s = insert j Pb) ∨ (j ∈ Pb ∧ used c D s = insert j Pa))
  have hbase : Inv 0 := by
    refine ⟨A, a0, b0, {a0, b0}, P1, P0, hA, rfl, ha0x, hb0x, by simp [ha0x.symm, hb0x.symm],
      rfl, rfl, he0, ha6, hb6, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
      hdisj01.symm, hP1c, hP0c, card_pair hab0, by simp, by simp, ?_⟩
    intro s hs hsu hsv
    exact ((show s = a0 ∨ s = b0 by simpa using hs).elim hsu hsv).elim
  have hnext (k : ℕ) (hk : Inv k) : Inv (k + 1) := by
    obtain ⟨D, u, v, S, Pa, Pb, hD, hDphi, hux0, hvx0, hx0S, hr0, hu0,
      huvE, hru, hrv, hPa, hPb, hpairP, hdisj, hPac, hPbc, hSc, huS, hvS, hInv⟩ := hk
    obtain ⟨w, i, hwx0, hvwD, hiPa, hiPb, hwu, hwv, hrw5, husedw,
      hD', hD'phi, hrem_vw, hD'u, hD'v, hD'w, hD'uv, hD'uw, hD'uu, hD'r, hD'uoth⟩ :=
      hstep_tight hD hDphi hvx0 ⟨hr0, hu0⟩ huvE hru hrv Pa Pb hPa hPb hpairP hdisj hPbc
    have hwS : w ∉ S := by
      intro hmem
      obtain ⟨j, z, _, hzv, hwzD, hcase⟩ := hInv w hmem hwu hwv
      rcases hcase with ⟨hjPa, hws⟩ | ⟨hjPb, hws⟩
      · have heq : insert i Pb = insert j Pb := husedw.symm.trans hws
        have hij : i = j := by
          have him : i ∈ insert j Pb := heq ▸ mem_insert_self i Pb
          exact (mem_insert.mp him).resolve_right hiPb
        subst hij
        have hpeq : (({v, w} : B), i) = (({w, z} : B), i) := by
          by_contra hne
          exact disjoint_left.mp ((hD.2 _ hvwD _ hwzD hne).2 rfl)
            (show w ∈ ({v, w} : B) by simp) (show w ∈ ({w, z} : B) by simp)
        have hfeq : ({v, w} : B) = {w, z} := congrArg Prod.fst hpeq
        have hzm : z ∈ ({v, w} : B) := hfeq ▸ (by simp : z ∈ ({w, z} : B))
        have hzw : z ≠ w := (mem_pair_ne (hD.1 _ hwzD).1).symm
        exact hzv ((show z = v ∨ z = w by simpa using hzm).resolve_right hzw)
      · have h1 : (used c D w ∩ Pb).card = 3 := by
          rw [husedw, show insert i Pb ∩ Pb = Pb from inter_eq_right.mpr (subset_insert i Pb), hPbc]
        have h2 : (used c D w ∩ Pb).card = 1 := by
          have heq : insert j Pa ∩ Pb = {j} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | hxPa, hxPb⟩
              · rfl
              · exact (disjoint_left.mp hdisj hxPa hxPb).elim
            · rintro rfl; exact ⟨Or.inl rfl, hjPb⟩
          rw [hws, heq, card_singleton]
        omega
    let D' := insert (({u, v} : B), i) (D.erase (({v, w} : B), i))
    refine ⟨D', v, w, insert w S, Pb, Pa, hD', hD'phi, hvx0, hwx0,
      by simp [hwx0.symm, hx0S],
      (hD'r x0 hux0.symm hwx0.symm).trans hr0, (hD'uoth x0 hux0.symm hwx0.symm).trans hu0,
      hrem_vw, hD'v, hD'w, hD'uw, hD'uv, hpairP.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩),
      hdisj.symm, hPbc, hPac,
      by rw [card_insert_of_notMem hwS, hSc], mem_insert_of_mem hvS, mem_insert_self w S, ?_⟩
    intro s hs hsv hsw
    have hsS : s ∈ S := (mem_insert.mp hs).resolve_left hsw
    by_cases hsu : s = u
    · subst hsu
      exact ⟨i, v, mem_insert_of_mem hvS, hwv.symm, mem_insert_self _ _, Or.inr ⟨hiPa, hD'uu⟩⟩
    · obtain ⟨j, z, hzS, _, hszD, hcase⟩ := hInv s hsS hsu hsv
      have hzw : z ≠ w := fun e => hwS (e ▸ hzS)
      have hne_vw : (({s, z} : B), j) ≠ (({v, w} : B), i) := fun e => by
        have hfeq : ({s, z} : B) = {v, w} := congrArg Prod.fst e
        have hwm : w ∈ ({s, z} : B) := hfeq.symm ▸ (by simp : w ∈ ({v, w} : B))
        exact (show w = s ∨ w = z by simpa using hwm).elim hsw.symm hzw.symm
      have hszD' : (({s, z} : B), j) ∈ D' :=
        mem_insert_of_mem (mem_erase.mpr ⟨hne_vw, hszD⟩)
      have hus : used c D' s = used c D s := hD'uoth s hsu hsw
      refine ⟨j, z, mem_insert_of_mem hzS, hzw, hszD', ?_⟩
      rw [hus]
      exact hcase.symm
  have h11 : Inv 11 :=
    hnext 10 (hnext 9 (hnext 8 (hnext 7 (hnext 6 (hnext 5 (hnext 4 (hnext 3 (hnext 2 (hnext 1 (hnext 0 hbase))))))))))
  obtain ⟨_, _, _, S, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSc, _⟩ := h11
  have hle : S.card ≤ 12 := (card_le_univ S).trans (by simp)
  omega

-- Two disjoint edges {a1, b1}, {a2, b2} in S_6 \ {x0} with used a1 = used a2 = Pb, used b1 = used b2 = Pa,
-- and x0 = (6, 4) with Pb ⊆ used x0, is impossible!
private lemma no_two_disj_s6_edges {L M : S} (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {a1 b1 a2 b2 : V} (ha1x : a1 ≠ x0) (hb1x : b1 ≠ x0) (ha2x : a2 ≠ x0) (hb2x : b2 ≠ x0)
    (ha12 : a1 ≠ a2) (hb12 : b1 ≠ b2)
    (he1 : ({a1, b1} : B) ∈ remaining M A) (he2 : ({a2, b2} : B) ∈ remaining M A)
    (hra1 : rdeg M A a1 = 6) (hrb1 : rdeg M A b1 = 6)
    (hra2 : rdeg M A a2 = 6) (hrb2 : rdeg M A b2 = 6) (hrx0 : rdeg M A x0 = 6)
    {Pa Pb : Finset I} (hPa : Pa.card = 3) (hPb : Pb.card = 3) (hdisj : Disjoint Pa Pb)
    (hua1 : used c A a1 = Pb) (hub1 : used c A b1 = Pa)
    (hua2 : used c A a2 = Pb) (hub2 : used c A b2 = Pa)
    (hPb0 : Pb ⊆ used c A x0) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hu04 : (used c A x0).card ≤ 4 := by
    have := rdeg_add_used_le_of_pd hM hc hA hx0_pd.le (by omega); omega
  let E := remaining M A
  let VPa := (univ : B).filter fun v => v ≠ x0 ∧ Pa ⊆ used c A v ∧ (used c A v).card ≤ 4
  let VPb := (univ : B).filter fun v => Pb ⊆ used c A v ∧ (used c A v).card ≤ 4
  let R := (univ : B) \ (VPa ∪ VPb)
  have hdisjV : Disjoint VPa VPb := by
    rw [disjoint_left]; intro v hva hvb
    have hPa_v := (mem_filter.mp hva).2.2.1
    have hPb_v := (mem_filter.mp hvb).2.1
    have hle4 := (mem_filter.mp hvb).2.2
    have h6 : 6 ≤ (used c A v).card := by
      have h := card_le_card (union_subset hPa_v hPb_v)
      rw [card_union_of_disjoint hdisj, hPa, hPb] at h; exact h
    omega
  have hindA : ∀ u ∈ VPa, ∀ v ∈ VPa, ({u, v} : B) ∉ E := by
    intro u hu v hv he
    have h6 := no_add_gt hA hmin he
    have hPu := (mem_filter.mp hu).2.2.1; have hPv := (mem_filter.mp hv).2.2.1
    have hcu := (mem_filter.mp hu).2.2.2; have hcv := (mem_filter.mp hv).2.2.2
    have hi := card_union_add_card_inter (used c A u) (used c A v)
    have h3 : 3 ≤ (used c A u ∩ used c A v).card := by
      rw [← hPa]; exact card_le_card (subset_inter hPu hPv)
    rw [no_add hA hmin he, card_univ, Fintype.card_fin] at hi
    omega
  have hindB : ∀ u ∈ VPb, ∀ v ∈ VPb, ({u, v} : B) ∉ E := by
    intro u hu v hv he
    have hPu := (mem_filter.mp hu).2.1; have hPv := (mem_filter.mp hv).2.1
    have hcu := (mem_filter.mp hu).2.2; have hcv := (mem_filter.mp hv).2.2
    have hi := card_union_add_card_inter (used c A u) (used c A v)
    have h3 : 3 ≤ (used c A u ∩ used c A v).card := by
      rw [← hPb]; exact card_le_card (subset_inter hPu hPv)
    rw [no_add hA hmin he, card_univ, Fintype.card_fin] at hi
    omega
  have hhas_M_in_A {a b : V} (hax : a ≠ x0) (he : ({a, b} : B) ∈ E) (hra : rdeg M A a = 6) (hrb : rdeg M A b = 6)
      (hua : used c A a = Pb) (hub : used c A b = Pa) : ∃ w ∈ VPa, ({a, w} : B) ∉ E := by
    have hac_pos : 0 < ac A a := by
      have := residual_split hA a; have := d_bound hM a; have := used_card hc hA a; rw [hua, hPb] at this; omega
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (ai A a).card from hac_pos)
    obtain ⟨hpA, hap⟩ := mem_filter.mp hp
    obtain ⟨w, _, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hap
    have hp' : (({a, w} : B), p.2) ∈ A := by simpa [← hpe] using hpA
    have hiPb : p.2 ∈ Pb := hua ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp', by simp, rfl⟩)
    have hiPa : p.2 ∉ Pa := disjoint_right.mp hdisj hiPb
    have he' : ({b, a} : B) ∈ E := by rwa [pair_comm]
    obtain ⟨_, hrw5⟩ := swap_rdeg_ge hA hmin he' hp' (hub.symm ▸ hiPa)
    have hun := recolor_used_univ hA hmin he' hp' (hub.symm ▸ hiPa)
    have hPaw : Pa ⊆ used c A w := fun j hj => by
      have hm : j ∈ used c A a ∪ used c A w := by rw [hun]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (hua.symm ▸ disjoint_left.mp hdisj hj)
    have hwx0 : w ≠ x0 := fun eq => by
      subst w
      have h6 : 6 ≤ (used c A x0).card := by
        have h := card_le_card (union_subset hPaw hPb0)
        rw [card_union_of_disjoint hdisj, hPa, hPb] at h; exact h
      omega
    have hcuw4 : (used c A w).card ≤ 4 := by
      have := rdeg_add_used_le_of_pd hM hc hA (huniq w hwx0) (by omega); omega
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, hwx0, hPaw, hcuw4⟩, fun hE =>
      (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hp', rfl⟩)⟩
  have hhas_M_in_B {a b : V} (he : ({a, b} : B) ∈ E) (hra : rdeg M A a = 6) (hrb : rdeg M A b = 6)
      (hua : used c A a = Pb) (hub : used c A b = Pa) : ∃ w ∈ VPb, ({b, w} : B) ∉ E := by
    have hac_pos : 0 < ac A b := by
      have := residual_split hA b; have := d_bound hM b; have := used_card hc hA b; rw [hub, hPa] at this; omega
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (ai A b).card from hac_pos)
    obtain ⟨hpA, hbp⟩ := mem_filter.mp hp
    obtain ⟨w, _, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hbp
    have hp' : (({b, w} : B), p.2) ∈ A := by simpa [← hpe] using hpA
    have hiPa : p.2 ∈ Pa := hub ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp', by simp, rfl⟩)
    have hiPb : p.2 ∉ Pb := disjoint_left.mp hdisj hiPa
    obtain ⟨_, hrw5⟩ := swap_rdeg_ge hA hmin he hp' (hua.symm ▸ hiPb)
    have hun := recolor_used_univ hA hmin he hp' (hua.symm ▸ hiPb)
    have hPbw : Pb ⊆ used c A w := fun j hj => by
      have hm : j ∈ used c A b ∪ used c A w := by rw [hun]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (hub.symm ▸ disjoint_right.mp hdisj hj)
    have hcuw4 : (used c A w).card ≤ 4 := by
      by_cases hwx0 : w = x0
      · subst w; exact hu04
      · have := rdeg_add_used_le_of_pd hM hc hA (huniq w hwx0) (by omega); omega
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, hPbw, hcuw4⟩, fun hE =>
      (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hp', rfl⟩)⟩
  have ha1B : a1 ∈ VPb := mem_filter.mpr ⟨mem_univ _, hua1 ▸ Subset.refl _, by rw [hua1, hPb]; omega⟩
  have ha2B : a2 ∈ VPb := mem_filter.mpr ⟨mem_univ _, hua2 ▸ Subset.refl _, by rw [hua2, hPb]; omega⟩
  have hx0B : x0 ∈ VPb := mem_filter.mpr ⟨mem_univ _, hPb0, hu04⟩
  have hb1A : b1 ∈ VPa := mem_filter.mpr ⟨mem_univ _, hb1x, hub1 ▸ Subset.refl _, by rw [hub1, hPa]; omega⟩
  have hb2A : b2 ∈ VPa := mem_filter.mpr ⟨mem_univ _, hb2x, hub2 ▸ Subset.refl _, by rw [hub2, hPa]; omega⟩
  let B3 : B := {a1, a2, x0}
  let A2 : B := {b1, b2}
  have hB3_card : B3.card = 3 := by
    rw [card_insert_of_notMem (by simp [ha12, ha1x]), card_pair ha2x]
  have hA2_card : A2.card = 2 := card_pair hb12
  have hB3_sub : B3 ⊆ VPb := fun v hv => by
    rcases (show v = a1 ∨ v = a2 ∨ v = x0 by simpa [B3] using hv) with rfl | rfl | rfl <;> assumption
  have hA2_sub : A2 ⊆ VPa := fun v hv => by
    rcases (show v = b1 ∨ v = b2 by simpa [A2] using hv) with rfl | rfl <;> assumption
  have hB3A2_disj : Disjoint B3 A2 := hdisjV.symm.mono hB3_sub hA2_sub
  have hdegR_B (v : V) (hvB : v ∈ VPb) (hrv : rdeg M A v = 6) :
      6 ≤ (nb E v ∩ VPa).card + (nb E v ∩ R).card := by
    have hsub : nb E v ⊆ (nb E v ∩ VPa) ∪ (nb E v ∩ R) := by
      intro w hw
      by_cases hwA : w ∈ VPa
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwA⟩)
      · have hwB : w ∉ VPb := fun h => hindB v hvB w h (mem_nb.mp hw)
        exact mem_union_right _ (mem_inter.mpr ⟨hw, mem_sdiff.mpr ⟨mem_univ _, by simp [hwA, hwB]⟩⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [nb_card hrem2] at hle; change rdeg M A v ≤ _ at hle; omega
  have hdegR_A (v : V) (hvA : v ∈ VPa) (hrv : rdeg M A v = 6) :
      6 ≤ (nb E v ∩ VPb).card + (nb E v ∩ R).card := by
    have hsub : nb E v ⊆ (nb E v ∩ VPb) ∪ (nb E v ∩ R) := by
      intro w hw
      by_cases hwB : w ∈ VPb
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwB⟩)
      · have hwA : w ∉ VPa := fun h => hindA v hvA w h (mem_nb.mp hw)
        exact mem_union_right _ (mem_inter.mpr ⟨hw, mem_sdiff.mpr ⟨mem_univ _, by simp [hwA, hwB]⟩⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [nb_card hrem2] at hle; change rdeg M A v ≤ _ at hle; omega
  obtain ⟨wa1, hwa1A, hwa1N⟩ := hhas_M_in_A ha1x he1 hra1 hrb1 hua1 hub1
  obtain ⟨wa2, hwa2A, hwa2N⟩ := hhas_M_in_A ha2x he2 hra2 hrb2 hua2 hub2
  obtain ⟨wb1, hwb1B, hwb1N⟩ := hhas_M_in_B he1 hra1 hrb1 hua1 hub1
  obtain ⟨wb2, hwb2B, hwb2N⟩ := hhas_M_in_B he2 hra2 hrb2 hua2 hub2
  have hleA1 : (nb E a1 ∩ VPa).card + 1 ≤ VPa.card := by
    have hsub : nb E a1 ∩ VPa ⊆ VPa.erase wa1 := fun w hw =>
      mem_erase.mpr ⟨fun e => hwa1N (e ▸ mem_nb.mp (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hwa1A] at hle
    have hpos := card_pos.mpr ⟨wa1, hwa1A⟩; omega
  have hleA2 : (nb E a2 ∩ VPa).card + 1 ≤ VPa.card := by
    have hsub : nb E a2 ∩ VPa ⊆ VPa.erase wa2 := fun w hw =>
      mem_erase.mpr ⟨fun e => hwa2N (e ▸ mem_nb.mp (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hwa2A] at hle
    have hpos := card_pos.mpr ⟨wa2, hwa2A⟩; omega
  have hleB1 : (nb E b1 ∩ VPb).card + 1 ≤ VPb.card := by
    have hsub : nb E b1 ∩ VPb ⊆ VPb.erase wb1 := fun w hw =>
      mem_erase.mpr ⟨fun e => hwb1N (e ▸ mem_nb.mp (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hwb1B] at hle
    have hpos := card_pos.mpr ⟨wb1, hwb1B⟩; omega
  have hleB2 : (nb E b2 ∩ VPb).card + 1 ≤ VPb.card := by
    have hsub : nb E b2 ∩ VPb ⊆ VPb.erase wb2 := fun w hw =>
      mem_erase.mpr ⟨fun e => hwb2N (e ▸ mem_nb.mp (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hwb2B] at hle
    have hpos := card_pos.mpr ⟨wb2, hwb2B⟩; omega
  have hleAx0 : (nb E x0 ∩ VPa).card ≤ VPa.card := card_le_card inter_subset_right
  have hsum_lb : 34 ≤ (∑ v ∈ B3 ∪ A2, (nb E v ∩ R).card) + 3 * VPa.card + 2 * VPb.card := by
    rw [sum_union hB3A2_disj]
    have hsB : ∑ v ∈ B3, (nb E v ∩ R).card =
        (nb E a1 ∩ R).card + (nb E a2 ∩ R).card + (nb E x0 ∩ R).card := by
      dsimp only [B3]; rw [sum_insert (by simp [ha12, ha1x]), sum_insert (by simp [ha2x]), sum_singleton]; omega
    have hsA : ∑ v ∈ A2, (nb E v ∩ R).card = (nb E b1 ∩ R).card + (nb E b2 ∩ R).card := by
      dsimp only [A2]; rw [sum_insert (by simp [hb12]), sum_singleton]
    rw [hsB, hsA]
    have := hdegR_B a1 ha1B hra1; have := hdegR_B a2 ha2B hra2; have := hdegR_B x0 hx0B hrx0
    have := hdegR_A b1 hb1A hrb1; have := hdegR_A b2 hb2A hrb2
    omega
  -- Every v ∈ R has (nb E v ∩ (B3 ∪ A2)).card ≤ 3
  have hR_ub (v : V) (hv : v ∈ R) : (nb E v ∩ (B3 ∪ A2)).card ≤ 3 := by
    have hvx0 : v ≠ x0 := fun e => (mem_sdiff.mp hv).2 (mem_union_right _ (e ▸ hx0B))
    by_cases hA0 : (nb E v ∩ A2).card = 0
    · have hsub : nb E v ∩ (B3 ∪ A2) ⊆ B3 := fun w hw => by
        obtain ⟨hwE, hwBA⟩ := mem_inter.mp hw
        refine (mem_union.mp hwBA).resolve_right fun hwA => ?_
        have hpos : 0 < (nb E v ∩ A2).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwE, hwA⟩⟩
        omega
      exact (card_le_card hsub).trans hB3_card.le
    · obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hA0)
      have hbE := mem_nb.mp (mem_inter.mp hb).1
      have hub : used c A b = Pa := by
        rcases (show b = b1 ∨ b = b2 by simpa [A2] using (mem_inter.mp hb).2) with rfl | rfl <;> assumption
      have hPbv : Pb ⊆ used c A v := fun j hj => by
        have hm : j ∈ used c A v ∪ used c A b := by rw [no_add hA hmin hbE]; exact mem_univ _
        exact (mem_union.mp hm).resolve_right (hub.symm ▸ disjoint_right.mp hdisj hj)
      by_cases ha12_e : a1 ∈ nb E v ∨ a2 ∈ nb E v
      · have hPav : Pa ⊆ used c A v := fun j hj => by
          rcases ha12_e with h | h
          · have hm : j ∈ used c A v ∪ used c A a1 := by rw [no_add hA hmin (mem_nb.mp h)]; exact mem_univ _
            exact (mem_union.mp hm).resolve_right (hua1.symm ▸ disjoint_left.mp hdisj hj)
          · have hm : j ∈ used c A v ∪ used c A a2 := by rw [no_add hA hmin (mem_nb.mp h)]; exact mem_univ _
            exact (mem_union.mp hm).resolve_right (hua2.symm ▸ disjoint_left.mp hdisj hj)
        have hcu6 : 6 ≤ (used c A v).card := by
          have h := card_le_card (union_subset hPav hPbv)
          rw [card_union_of_disjoint hdisj, hPa, hPb] at h; exact h
        have h9v := rdeg_add_used_le_of_pd hM hc hA (huniq v hvx0) (by omega)
        have hle : (nb E v ∩ (B3 ∪ A2)).card ≤ rdeg M A v := by
          change (nb E v ∩ (B3 ∪ A2)).card ≤ PairDegree E v
          rw [← nb_card hrem2]; exact card_le_card inter_subset_left
        omega
      · push Not at ha12_e
        have hsub : nb E v ∩ (B3 ∪ A2) ⊆ insert x0 A2 := fun w hw => by
          obtain ⟨hwE, hwBA⟩ := mem_inter.mp hw
          rcases mem_union.mp hwBA with hwB | hwA
          · rcases (show w = a1 ∨ w = a2 ∨ w = x0 by simpa [B3] using hwB) with rfl | rfl | rfl
            · exact (ha12_e.1 hwE).elim
            · exact (ha12_e.2 hwE).elim
            · exact mem_insert_self _ _
          · exact mem_insert_of_mem hwA
        have hx0A2 : x0 ∉ A2 := fun h => disjoint_left.mp hB3A2_disj (by simp [B3]) h
        exact (card_le_card hsub).trans (by rw [card_insert_of_notMem hx0A2, hA2_card])
  have hsum_ub : ∑ v ∈ B3 ∪ A2, (nb E v ∩ R).card ≤ 3 * R.card := by
    rw [double_count_nb E (B3 ∪ A2) R]
    calc ∑ v ∈ R, (nb E v ∩ (B3 ∪ A2)).card
        ≤ ∑ _v ∈ R, 3 := sum_le_sum hR_ub
      _ = 3 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hpart : VPa.card + VPb.card + R.card = 12 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (VPa ∪ VPb))
    change R.card + (VPa ∪ VPb).card = (univ : B).card at h1
    rw [card_union_of_disjoint hdisjV, card_univ, Fintype.card_fin] at h1
    omega
  have hB3_le : 3 ≤ VPb.card := by rw [← hB3_card]; exact card_le_card hB3_sub
  omega

-- 4-cycle x0 - b1 - a - b2 - x0 in S_6 is impossible when rdeg x0 = 6!
private lemma no_c4_with_x0 {L M : S} (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {b1 a b2 : V} (hb1x : b1 ≠ x0) (hax : a ≠ x0) (hb2x : b2 ≠ x0)
    (hb12 : b1 ≠ b2)
    (he01 : ({x0, b1} : B) ∈ remaining M A) (he1a : ({b1, a} : B) ∈ remaining M A)
    (hea2 : ({a, b2} : B) ∈ remaining M A) (he20 : ({b2, x0} : B) ∈ remaining M A)
    (hrx0 : rdeg M A x0 = 6) (hrb1 : rdeg M A b1 = 6)
    (hra : rdeg M A a = 6) (hrb2 : rdeg M A b2 = 6) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  have h9b1 := rdeg_add_used_le_of_pd hM hc hA (huniq b1 hb1x) (by omega)
  have h9a := rdeg_add_used_le_of_pd hM hc hA (huniq a hax) (by omega)
  have h9b2 := rdeg_add_used_le_of_pd hM hc hA (huniq b2 hb2x) (by omega)
  have h10x0 := rdeg_add_used_le_of_pd hM hc hA hx0_pd.le (by omega)
  let Pa := used c A b1
  let Pb := used c A a
  have h6_1a := no_add_gt hA hmin he1a
  have h6_a2 := no_add_gt hA hmin hea2
  have hPac : Pa.card = 3 := by change (used c A b1).card = 3; omega
  have hPbc : Pb.card = 3 := by change (used c A a).card = 3; omega
  have hdisj : Disjoint Pa Pb := by
    have h := card_union_add_card_inter Pa Pb
    rw [no_add hA hmin he1a, card_univ, Fintype.card_fin] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hub2 : used c A b2 = Pa := by
    have hsub : Pa ⊆ used c A b2 := fun i hi => by
      have hm : i ∈ used c A a ∪ used c A b2 := by rw [no_add hA hmin hea2]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (disjoint_left.mp hdisj hi)
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hPb0 : Pb ⊆ used c A x0 := fun i hi => by
    have hm : i ∈ used c A x0 ∪ used c A b1 := by rw [no_add hA hmin he01]; exact mem_univ _
    exact (mem_union.mp hm).resolve_right (disjoint_right.mp hdisj hi)
  have hcu0_4 : (used c A x0).card ≤ 4 := by omega
  -- Define VPa, VPb, R
  let VPa := (univ : B).filter fun v => v ≠ x0 ∧ Pa ⊆ used c A v ∧ (used c A v).card ≤ 4
  let VPb := (univ : B).filter fun v => Pb ⊆ used c A v ∧ (used c A v).card ≤ 4
  let R := (univ : B) \ (VPa ∪ VPb)
  have hdisjV : Disjoint VPa VPb := by
    rw [disjoint_left]; intro v hva hvb
    have h6 : 6 ≤ (used c A v).card := by
      have h := card_le_card (union_subset (mem_filter.mp hva).2.2.1 (mem_filter.mp hvb).2.1)
      rw [card_union_of_disjoint hdisj, hPac, hPbc] at h; exact h
    have := (mem_filter.mp hvb).2.2; omega
  have hindA : ∀ u ∈ VPa, ∀ v ∈ VPa, ({u, v} : B) ∉ E := by
    intro u hu v hv he
    have hi := card_union_add_card_inter (used c A u) (used c A v)
    have h3 : 3 ≤ (used c A u ∩ used c A v).card := by
      rw [← hPac]; exact card_le_card (subset_inter (mem_filter.mp hu).2.2.1 (mem_filter.mp hv).2.2.1)
    rw [no_add hA hmin he, card_univ, Fintype.card_fin] at hi
    have := (mem_filter.mp hu).2.2.2; have := (mem_filter.mp hv).2.2.2; omega
  have hindB : ∀ u ∈ VPb, ∀ v ∈ VPb, ({u, v} : B) ∉ E := by
    intro u hu v hv he
    have hi := card_union_add_card_inter (used c A u) (used c A v)
    have h3 : 3 ≤ (used c A u ∩ used c A v).card := by
      rw [← hPbc]; exact card_le_card (subset_inter (mem_filter.mp hu).2.1 (mem_filter.mp hv).2.1)
    rw [no_add hA hmin he, card_univ, Fintype.card_fin] at hi
    have := (mem_filter.mp hu).2.2; have := (mem_filter.mp hv).2.2; omega
  -- Get M-neighbors w1 of b1, w2 of b2 (both in VPb \ {a, x0}, distinct!) and wa of a (in VPa)
  have hget_w {b : V} (hbx : b ≠ x0) (heb : ({a, b} : B) ∈ E) (heb0 : ({x0, b} : B) ∈ E)
      (hrb : rdeg M A b = 6) (hub : used c A b = Pa) :
      ∃ w i, w ∈ VPb ∧ w ≠ a ∧ w ≠ x0 ∧ rdeg M A w = 5 ∧ i ∈ Pa ∧
        (({b, w} : B), i) ∈ A ∧ used c A w = insert i Pb := by
    have hac_pos : 0 < ac A b := by
      have := residual_split hA b; have := d_bound hM b; have := used_card hc hA b; rw [hub, hPac] at this; omega
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (ai A b).card from hac_pos)
    obtain ⟨hpA, hbp⟩ := mem_filter.mp hp
    obtain ⟨w, _, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hbp
    have hp' : (({b, w} : B), p.2) ∈ A := by simpa [← hpe] using hpA
    have hiPa : p.2 ∈ Pa := hub ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp', by simp, rfl⟩)
    have hiPb : p.2 ∉ Pb := disjoint_left.mp hdisj hiPa
    obtain ⟨_, hrw5⟩ := swap_rdeg_ge hA hmin heb hp' hiPb
    have hun := recolor_used_univ hA hmin heb hp' hiPb
    have hPbw : Pb ⊆ used c A w := fun j hj => by
      have hm : j ∈ used c A b ∪ used c A w := by rw [hun]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (hub.symm ▸ disjoint_right.mp hdisj hj)
    have hwa : w ≠ a := fun e => by
      subst e; exact (mem_sdiff.mp heb).2 (mem_image.mpr ⟨_, hp', pair_comm _ _⟩)
    have hwx0 : w ≠ x0 := fun e => by
      subst e; exact (mem_sdiff.mp heb0).2 (mem_image.mpr ⟨_, hp', pair_comm _ _⟩)
    have h9w := rdeg_add_used_le_of_pd hM hc hA (huniq w hwx0) (by omega)
    have hsubw : insert p.2 Pb ⊆ used c A w := insert_subset_iff.mpr
      ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp', by simp, rfl⟩), hPbw⟩
    have h4w : 4 ≤ (used c A w).card := by
      have h := card_le_card hsubw; rw [card_insert_of_notMem hiPb, hPbc] at h; exact h
    have huw_eq : used c A w = insert p.2 Pb :=
      (eq_of_subset_of_card_le hsubw (by rw [card_insert_of_notMem hiPb, hPbc]; omega)).symm
    exact ⟨w, p.2, mem_filter.mpr ⟨mem_univ _, hPbw, by omega⟩, hwa, hwx0, by omega, hiPa, hp', huw_eq⟩
  obtain ⟨w1, i1, hw1B, hw1a, hw1x0, hrw1, hi1Pa, hp1A, huw1⟩ :=
    hget_w hb1x (by rwa [pair_comm]) he01 hrb1 rfl
  obtain ⟨w2, i2, hw2B, hw2a, hw2x0, hrw2, hi2Pa, hp2A, huw2⟩ :=
    hget_w hb2x hea2 (by rwa [pair_comm]) hrb2 hub2
  have hw12 : w1 ≠ w2 := by
    intro eq; subst eq
    have hpne : (({b1, w1} : B), i1) ≠ (({b2, w1} : B), i2) := fun h => by
      have hf : ({b1, w1} : B) = {b2, w1} := congrArg Prod.fst h
      have hb1m : b1 ∈ ({b2, w1} : B) := hf ▸ (by simp : b1 ∈ ({b1, w1} : B))
      have hb1w : b1 ≠ w1 := mem_pair_ne (hA.1 _ hp1A).1
      exact (show b1 = b2 ∨ b1 = w1 by simpa using hb1m).elim hb12 hb1w
    have hi12 : i1 ≠ i2 := fun e =>
      disjoint_left.mp ((hA.2 _ hp1A _ hp2A hpne).2 e)
        (show w1 ∈ ({b1, w1} : B) by simp) (show w1 ∈ ({b2, w1} : B) by simp)
    have hi2_in : i2 ∈ insert i1 Pb := huw1 ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp2A, by simp, rfl⟩)
    exact disjoint_left.mp hdisj hi2Pa ((mem_insert.mp hi2_in).resolve_left hi12.symm)
  -- M-neighbor wa of a in VPa
  have hwa_ex : ∃ wa ∈ VPa, ({a, wa} : B) ∉ E := by
    have hac_pos : 0 < ac A a := by
      have := residual_split hA a; have := d_bound hM a; have := used_card hc hA a; rw [show (used c A a).card = 3 from hPbc] at this; omega
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (ai A a).card from hac_pos)
    obtain ⟨hpA, hap⟩ := mem_filter.mp hp
    obtain ⟨wa, _, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hap
    have hp' : (({a, wa} : B), p.2) ∈ A := by simpa [← hpe] using hpA
    have hiPb : p.2 ∈ Pb := mem_union_right _ (mem_pc.mpr ⟨_, hp', by simp, rfl⟩)
    have hiPa : p.2 ∉ Pa := disjoint_right.mp hdisj hiPb
    obtain ⟨_, hrwa5⟩ := swap_rdeg_ge hA hmin he1a hp' hiPa
    have hun := recolor_used_univ hA hmin he1a hp' hiPa
    have hPawa : Pa ⊆ used c A wa := fun j hj => by
      have hm : j ∈ used c A a ∪ used c A wa := by rw [hun]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (disjoint_left.mp hdisj hj)
    have hwax0 : wa ≠ x0 := fun eq => by
      subst wa
      have h6 : 6 ≤ (used c A x0).card := by
        have h := card_le_card (union_subset hPawa hPb0)
        rw [card_union_of_disjoint hdisj, hPac, hPbc] at h; exact h
      omega
    have hcuwa4 : (used c A wa).card ≤ 4 := by
      have := rdeg_add_used_le_of_pd hM hc hA (huniq wa hwax0) (by omega); omega
    exact ⟨wa, mem_filter.mpr ⟨mem_univ _, hwax0, hPawa, hcuwa4⟩,
      fun hE => (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hp', rfl⟩)⟩
  obtain ⟨wa, hwaA, hwaN⟩ := hwa_ex
  -- Two M-neighbors u1, u2 of x0 with colors in Pb
  have hac0_3 : ac A x0 = 3 := by
    have := residual_split hA x0; have := d_bound hM x0; have := used_card hc hA x0; omega
  have hpcPb_ge2 : 2 ≤ (pc A x0 ∩ Pb).card := by
    have hsp := card_sdiff_add_card_inter (pc A x0) Pb
    have hsub : pc A x0 \ Pb ⊆ used c A x0 \ Pb := fun i hi =>
      mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset hPb0, hPbc] at hle
    rw [pc_card hA x0, hac0_3] at hsp; omega
  obtain ⟨j1, hj1, j2, hj2, hj12⟩ := one_lt_card.mp (show 1 < (pc A x0 ∩ Pb).card by omega)
  have hget_u {j : I} (hj : j ∈ pc A x0 ∩ Pb) :
      ∃ u, (({x0, u} : B), j) ∈ A ∧ u ∉ VPb ∧ ({u, b1} : B) ∉ E ∧ ({u, b2} : B) ∉ E := by
    obtain ⟨p, hpA, hx0p, hpi⟩ := mem_pc.mp (mem_inter.mp hj).1
    obtain ⟨u, _, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hx0p
    have hp' : (({x0, u} : B), j) ∈ A := by simpa [← hpe, ← hpi] using hpA
    have hjPa : j ∉ Pa := disjoint_right.mp hdisj (mem_inter.mp hj).2
    have he10 : ({b1, x0} : B) ∈ E := by rwa [pair_comm]
    obtain ⟨_, hru5⟩ := swap_rdeg_ge hA hmin he10 hp' hjPa
    have hun := recolor_used_univ hA hmin he10 hp' hjPa
    have hux0 : u ≠ x0 := (mem_pair_ne (hA.1 _ hp').1).symm
    have hcuu4 : (used c A u).card ≤ 4 := by
      have := rdeg_add_used_le_of_pd hM hc hA (huniq u hux0) (by omega); omega
    have hPa_diff : 2 ≤ (Pa \ used c A x0).card := by
      have hsub : Pa ∩ used c A x0 ⊆ used c A x0 \ Pb := fun i hi =>
        mem_sdiff.mpr ⟨(mem_inter.mp hi).2, disjoint_left.mp hdisj (mem_inter.mp hi).1⟩
      have h1 := card_le_card hsub; rw [card_sdiff_of_subset hPb0, hPbc] at h1
      have h2 := card_sdiff_add_card_inter Pa (used c A x0); rw [hPac] at h2; omega
    have hsub_u : Pa \ used c A x0 ⊆ used c A u := fun i hi => by
      have hm : i ∈ used c A x0 ∪ used c A u := by rw [hun]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hi).2
    have hu_notB : u ∉ VPb := fun huB => by
      have hPb_u := (mem_filter.mp huB).2.1
      have hdisj2 : Disjoint (Pa \ used c A x0) Pb := disjoint_of_subset_left sdiff_subset hdisj
      have h5 : 5 ≤ (used c A u).card := by
        have h := card_le_card (union_subset hsub_u hPb_u)
        rw [card_union_of_disjoint hdisj2, hPbc] at h; omega
      omega
    have hno_b {b : V} (hub : used c A b = Pa) : ({u, b} : B) ∉ E := fun hE => by
      have hdisj2 : Disjoint (used c A u ∩ Pb) (Pa \ used c A x0) :=
        disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right sdiff_subset hdisj.symm)
      have hle2 : (used c A u ∩ Pb).card ≤ 2 := by
        have h := card_le_card (union_subset (inter_subset_left (s₂ := Pb)) hsub_u)
        rw [card_union_of_disjoint hdisj2] at h; omega
      have hPb_sub : Pb ⊆ used c A u := fun i hi => by
        have hm : i ∈ used c A u ∪ used c A b := by rw [no_add hA hmin hE]; exact mem_univ _
        exact (mem_union.mp hm).resolve_right (hub.symm ▸ disjoint_right.mp hdisj hi)
      rw [inter_eq_right.mpr hPb_sub, hPbc] at hle2; omega
    exact ⟨u, hp', hu_notB, hno_b rfl, hno_b hub2⟩
  obtain ⟨u1, hu1A, hu1notB, hu1b1, hu1b2⟩ := hget_u hj1
  obtain ⟨u2, hu2A, hu2notB, hu2b1, hu2b2⟩ := hget_u hj2
  have hu12 : u1 ≠ u2 := fun eq => by
    subst eq
    exact (hA.2 _ hu1A _ hu2A (fun h => hj12 (congrArg Prod.snd h))).1 rfl
  -- Now count E(B4 ∪ A2, R) where B4 = {a, x0, w1, w2} ⊆ VPb, A2 = {b1, b2} ⊆ VPa
  have haB : a ∈ VPb := mem_filter.mpr ⟨mem_univ _, Subset.refl _, by rw [show (used c A a).card = 3 from hPbc]; omega⟩
  have hx0B : x0 ∈ VPb := mem_filter.mpr ⟨mem_univ _, hPb0, hcu0_4⟩
  have hb1A : b1 ∈ VPa := mem_filter.mpr ⟨mem_univ _, hb1x, Subset.refl _, by rw [show (used c A b1).card = 3 from hPac]; omega⟩
  have hb2A : b2 ∈ VPa := mem_filter.mpr ⟨mem_univ _, hb2x, hub2 ▸ Subset.refl _, by rw [hub2, hPac]; omega⟩
  let B4 : B := {a, x0, w1, w2}
  let A2 : B := {b1, b2}
  have hB4_card : B4.card = 4 := by
    rw [card_insert_of_notMem (by simp [hax, hw1a.symm, hw2a.symm]),
      card_insert_of_notMem (by simp [hw1x0.symm, hw2x0.symm]), card_pair hw12]
  have hA2_card : A2.card = 2 := card_pair hb12
  have hB4_sub : B4 ⊆ VPb := fun v hv => by
    rcases (show v = a ∨ v = x0 ∨ v = w1 ∨ v = w2 by simpa [B4] using hv) with rfl | rfl | rfl | rfl <;> assumption
  have hA2_sub : A2 ⊆ VPa := fun v hv => by
    rcases (show v = b1 ∨ v = b2 by simpa [A2] using hv) with rfl | rfl <;> assumption
  have hB4A2_disj : Disjoint B4 A2 := hdisjV.symm.mono hB4_sub hA2_sub
  have hdegR_B (v : V) (hvB : v ∈ VPb) : rdeg M A v ≤ (nb E v ∩ VPa).card + (nb E v ∩ R).card := by
    have hsub : nb E v ⊆ (nb E v ∩ VPa) ∪ (nb E v ∩ R) := by
      intro w hw
      by_cases hwA : w ∈ VPa
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwA⟩)
      · have hwB : w ∉ VPb := fun h => hindB v hvB w h (mem_nb.mp hw)
        exact mem_union_right _ (mem_inter.mpr ⟨hw, mem_sdiff.mpr ⟨mem_univ _, by simp [hwA, hwB]⟩⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [nb_card hrem2] at hle; exact hle
  have hdegR_A (v : V) (hvA : v ∈ VPa) : rdeg M A v ≤ (nb E v ∩ VPb).card + (nb E v ∩ R).card := by
    have hsub : nb E v ⊆ (nb E v ∩ VPb) ∪ (nb E v ∩ R) := by
      intro w hw
      by_cases hwB : w ∈ VPb
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwB⟩)
      · have hwA : w ∉ VPa := fun h => hindA v hvA w h (mem_nb.mp hw)
        exact mem_union_right _ (mem_inter.mpr ⟨hw, mem_sdiff.mpr ⟨mem_univ _, by simp [hwA, hwB]⟩⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [nb_card hrem2] at hle; exact hle
  let U2 : B := {u1, u2}
  have hU2_card : U2.card = 2 := card_pair hu12
  have hU2_part : (U2 ∩ VPa).card + (U2 ∩ R).card = 2 := by
    have hdisjU : Disjoint (U2 ∩ VPa) (U2 ∩ R) :=
      (disjoint_of_subset_left subset_union_left disjoint_sdiff).mono inter_subset_right inter_subset_right
    have hunU : (U2 ∩ VPa) ∪ (U2 ∩ R) = U2 := by
      ext u; simp only [mem_union, mem_inter, R, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hu
        by_cases huA : u ∈ VPa
        · exact Or.inl ⟨hu, huA⟩
        · have huB : u ∉ VPb := by
            rcases (show u = u1 ∨ u = u2 by simpa [U2] using hu) with rfl | rfl <;> assumption
          exact Or.inr ⟨hu, by simp [huA, huB]⟩
    rw [← card_union_of_disjoint hdisjU, hunU, hU2_card]
  have hle_a : (nb E a ∩ VPa).card + 1 ≤ VPa.card := by
    have hsub : nb E a ∩ VPa ⊆ VPa.erase wa := fun w hw =>
      mem_erase.mpr ⟨fun e => hwaN (e ▸ mem_nb.mp (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hwaA] at hle
    have hpos := card_pos.mpr ⟨wa, hwaA⟩; omega
  have hle_x0 : (nb E x0 ∩ VPa).card + (U2 ∩ VPa).card ≤ VPa.card := by
    have hdisj0 : Disjoint (nb E x0 ∩ VPa) (U2 ∩ VPa) := by
      rw [disjoint_left]; intro u huE huU
      have hE := mem_nb.mp (mem_inter.mp huE).1
      rcases (show u = u1 ∨ u = u2 by simpa [U2] using (mem_inter.mp huU).1) with rfl | rfl
      · exact (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hu1A, rfl⟩)
      · exact (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hu2A, rfl⟩)
    rw [← card_union_of_disjoint hdisj0]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hle_w1 : (nb E w1 ∩ VPa).card + 1 ≤ VPa.card := by
    have hsub : nb E w1 ∩ VPa ⊆ VPa.erase b1 := fun w hw =>
      mem_erase.mpr ⟨fun e => by
        have hE := mem_nb.mp (mem_inter.mp hw).1; rw [e, pair_comm] at hE
        exact (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hp1A, rfl⟩), (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hb1A] at hle
    have hpos := card_pos.mpr ⟨b1, hb1A⟩; omega
  have hle_w2 : (nb E w2 ∩ VPa).card + 1 ≤ VPa.card := by
    have hsub : nb E w2 ∩ VPa ⊆ VPa.erase b2 := fun w hw =>
      mem_erase.mpr ⟨fun e => by
        have hE := mem_nb.mp (mem_inter.mp hw).1; rw [e, pair_comm] at hE
        exact (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hp2A, rfl⟩), (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hb2A] at hle
    have hpos := card_pos.mpr ⟨b2, hb2A⟩; omega
  have hle_b1 : (nb E b1 ∩ VPb).card + 1 ≤ VPb.card := by
    have hsub : nb E b1 ∩ VPb ⊆ VPb.erase w1 := fun w hw =>
      mem_erase.mpr ⟨fun e => by
        have hE := mem_nb.mp (mem_inter.mp hw).1; rw [e] at hE
        exact (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hp1A, rfl⟩), (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hw1B] at hle
    have hpos := card_pos.mpr ⟨w1, hw1B⟩; omega
  have hle_b2 : (nb E b2 ∩ VPb).card + 1 ≤ VPb.card := by
    have hsub : nb E b2 ∩ VPb ⊆ VPb.erase w2 := fun w hw =>
      mem_erase.mpr ⟨fun e => by
        have hE := mem_nb.mp (mem_inter.mp hw).1; rw [e] at hE
        exact (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hp2A, rfl⟩), (mem_inter.mp hw).2⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hw2B] at hle
    have hpos := card_pos.mpr ⟨w2, hw2B⟩; omega
  have hsum_lb : 39 + (U2 ∩ VPa).card ≤
      (∑ v ∈ B4 ∪ A2, (nb E v ∩ R).card) + 4 * VPa.card + 2 * VPb.card := by
    rw [sum_union hB4A2_disj]
    have hsB : ∑ v ∈ B4, (nb E v ∩ R).card =
        (nb E a ∩ R).card + (nb E x0 ∩ R).card + (nb E w1 ∩ R).card + (nb E w2 ∩ R).card := by
      dsimp only [B4]
      rw [sum_insert (by simp [hax, hw1a.symm, hw2a.symm]),
        sum_insert (by simp [hw1x0.symm, hw2x0.symm]), sum_insert (by simp [hw12]), sum_singleton]; omega
    have hsA : ∑ v ∈ A2, (nb E v ∩ R).card = (nb E b1 ∩ R).card + (nb E b2 ∩ R).card := by
      dsimp only [A2]; rw [sum_insert (by simp [hb12]), sum_singleton]
    rw [hsB, hsA]
    have := hdegR_B a haB; have := hdegR_B x0 hx0B; have := hdegR_B w1 hw1B; have := hdegR_B w2 hw2B
    have := hdegR_A b1 hb1A; have := hdegR_A b2 hb2A
    omega
  -- Every v ∈ R has (nb E v ∩ (B4 ∪ A2)).card ≤ 4, and every v ∈ U2 ∩ R has ≤ 3!
  have hR_ub (v : V) (hv : v ∈ R) :
      (nb E v ∩ (B4 ∪ A2)).card ≤ if v ∈ U2 then 3 else 4 := by
    have hvx0 : v ≠ x0 := fun e => (mem_sdiff.mp hv).2 (mem_union_right _ (e ▸ hx0B))
    split_ifs with hvU
    · have hsub : nb E v ∩ (B4 ∪ A2) ⊆ B4.erase x0 := fun w hw => by
        obtain ⟨hwE, hwBA⟩ := mem_inter.mp hw
        rcases mem_union.mp hwBA with hwB | hwA
        · refine mem_erase.mpr ⟨fun e => ?_, hwB⟩
          subst e; have hE := mem_nb.mp hwE; rw [pair_comm] at hE
          rcases (show v = u1 ∨ v = u2 by simpa [U2] using hvU) with rfl | rfl
          · exact (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hu1A, rfl⟩)
          · exact (mem_sdiff.mp hE).2 (mem_image.mpr ⟨_, hu2A, rfl⟩)
        · exfalso
          rcases (show v = u1 ∨ v = u2 by simpa [U2] using hvU) with rfl | rfl <;>
          rcases (show w = b1 ∨ w = b2 by simpa [A2] using hwA) with rfl | rfl
          · exact hu1b1 (mem_nb.mp hwE)
          · exact hu1b2 (mem_nb.mp hwE)
          · exact hu2b1 (mem_nb.mp hwE)
          · exact hu2b2 (mem_nb.mp hwE)
      have hle := card_le_card hsub
      rw [card_erase_of_mem (by simp [B4]), hB4_card] at hle; exact hle
    · by_cases hA0 : (nb E v ∩ A2).card = 0
      · have hsub : nb E v ∩ (B4 ∪ A2) ⊆ B4 := fun w hw => by
          obtain ⟨hwE, hwBA⟩ := mem_inter.mp hw
          refine (mem_union.mp hwBA).resolve_right fun hwA => ?_
          have hpos : 0 < (nb E v ∩ A2).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwE, hwA⟩⟩
          omega
        exact (card_le_card hsub).trans hB4_card.le
      · obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hA0)
        have hbE := mem_nb.mp (mem_inter.mp hb).1
        have hub : used c A b = Pa := by
          rcases (show b = b1 ∨ b = b2 by simpa [A2] using (mem_inter.mp hb).2) with rfl | rfl
          · rfl
          · exact hub2
        have hPbv : Pb ⊆ used c A v := fun j hj => by
          have hm : j ∈ used c A v ∪ used c A b := by rw [no_add hA hmin hbE]; exact mem_univ _
          exact (mem_union.mp hm).resolve_right (hub.symm ▸ disjoint_right.mp hdisj hj)
        have hcu5 : 5 ≤ (used c A v).card := by
          by_contra! hle4
          exact (mem_sdiff.mp hv).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hPbv, by omega⟩))
        have h9v := rdeg_add_used_le_of_pd hM hc hA (huniq v hvx0) (by omega)
        have hle : (nb E v ∩ (B4 ∪ A2)).card ≤ rdeg M A v := by
          change (nb E v ∩ (B4 ∪ A2)).card ≤ PairDegree E v
          rw [← nb_card hrem2]; exact card_le_card inter_subset_left
        omega
  have hsum_ub : (∑ v ∈ B4 ∪ A2, (nb E v ∩ R).card) + (U2 ∩ R).card ≤ 4 * R.card := by
    rw [double_count_nb E (B4 ∪ A2) R]
    have h1 : (∑ v ∈ R, (nb E v ∩ (B4 ∪ A2)).card) + (U2 ∩ R).card =
        ∑ v ∈ R, ((nb E v ∩ (B4 ∪ A2)).card + if v ∈ U2 then 1 else 0) := by
      rw [sum_add_distrib, sum_boole, Nat.cast_id]
      congr 1; congr 1; ext v; simp [mem_inter, and_comm]
    rw [h1]
    calc ∑ v ∈ R, ((nb E v ∩ (B4 ∪ A2)).card + if v ∈ U2 then 1 else 0)
        ≤ ∑ _v ∈ R, 4 := sum_le_sum fun v hv => by have := hR_ub v hv; split_ifs at this ⊢ <;> omega
      _ = 4 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hpart : VPa.card + VPb.card + R.card = 12 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (VPa ∪ VPb))
    change R.card + (VPa ∪ VPb).card = (univ : B).card at h1
    rw [card_union_of_disjoint hdisjV, card_univ, Fintype.card_fin] at h1
    omega
  have hB4_le : 4 ≤ VPb.card := by rw [← hB4_card]; exact card_le_card hB4_sub
  omega

-- Helper: any 4-vertex path v0 - v1 - v2 - v3 in S_6 \ {x0} is impossible!
private lemma no_p4_no_x0 {L M : S} (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hmax0 : ∀ D, Valid c D → phi M D = phi M A → rdeg M D x0 ≤ rdeg M A x0)
    (hle6 : ∀ D, Valid c D → phi M D = phi M A → ∀ v, rdeg M D v ≤ 6)
    {v0 v1 v2 v3 : V} (h0x : v0 ≠ x0) (h1x : v1 ≠ x0) (h2x : v2 ≠ x0) (h3x : v3 ≠ x0)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (he01 : ({v0, v1} : B) ∈ remaining M A) (he12 : ({v1, v2} : B) ∈ remaining M A)
    (he23 : ({v2, v3} : B) ∈ remaining M A)
    (hr0 : rdeg M A v0 = 6) (hr1 : rdeg M A v1 = 6)
    (hr2 : rdeg M A v2 = 6) (hr3 : rdeg M A v3 = 6) : False := by
  have h90 := rdeg_add_used_le_of_pd hM hc hA (huniq v0 h0x) (by omega)
  have h91 := rdeg_add_used_le_of_pd hM hc hA (huniq v1 h1x) (by omega)
  have h92 := rdeg_add_used_le_of_pd hM hc hA (huniq v2 h2x) (by omega)
  have h93 := rdeg_add_used_le_of_pd hM hc hA (huniq v3 h3x) (by omega)
  let Pb := used c A v0
  let Pa := used c A v1
  have h6_01 := no_add_gt hA hmin he01
  have h6_12 := no_add_gt hA hmin he12
  have h6_23 := no_add_gt hA hmin he23
  have hPbc : Pb.card = 3 := by change (used c A v0).card = 3; omega
  have hPac : Pa.card = 3 := by change (used c A v1).card = 3; omega
  have hdisj : Disjoint Pa Pb := by
    have h := card_union_add_card_inter Pa Pb
    rw [union_comm, no_add hA hmin he01, card_univ, Fintype.card_fin] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have huv2 : used c A v2 = Pb := by
    have hsub : Pb ⊆ used c A v2 := fun i hi => by
      have hm : i ∈ used c A v1 ∪ used c A v2 := by rw [no_add hA hmin he12]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (disjoint_right.mp hdisj hi)
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have huv3 : used c A v3 = Pa := by
    have hsub : Pa ⊆ used c A v3 := fun i hi => by
      have hm : i ∈ used c A v2 ∪ used c A v3 := by rw [no_add hA hmin he23]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (huv2.symm ▸ disjoint_left.mp hdisj hi)
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  by_cases hrx5 : rdeg M A x0 ≤ 5
  · exact no_tight_six_edge_avoid_x0 hM hx0_pd huniq hc hA hmin hmax0 hle6 h0x h1x he01 hr0 hr1 (Or.inl hrx5)
  · have hrx6 : rdeg M A x0 = 6 := by have := hle6 A hA rfl x0; omega
    by_cases hPb0 : Pb ⊆ used c A x0
    · exact no_two_disj_s6_edges hM hx0_pd huniq hc hA hmin h0x h1x h2x h3x h02 h13
        he01 he23 hr0 hr1 hr2 hr3 hrx6 hPac hPbc hdisj rfl rfl huv2 huv3 hPb0
    · by_cases hPa0 : Pa ⊆ used c A x0
      · exact no_two_disj_s6_edges hM hx0_pd huniq hc hA hmin h1x h0x h3x h2x h13 h02
          (by rwa [pair_comm]) (by rwa [pair_comm]) hr1 hr0 hr3 hr2 hrx6 hPbc hPac hdisj.symm
          rfl rfl huv3 huv2 hPa0
      · exact no_tight_six_edge_avoid_x0 hM hx0_pd huniq hc hA hmin hmax0 hle6 h0x h1x he01 hr0 hr1
          (Or.inr ⟨hPb0, hPa0⟩)

-- Forest check: every nonempty W ⊆ S_6 has a vertex of degree ≤ 1 in W!
private lemma s6_forest {L M : S} (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hmax0 : ∀ D, Valid c D → phi M D = phi M A → rdeg M D x0 ≤ rdeg M A x0)
    (hle6 : ∀ D, Valid c D → phi M D = phi M A → ∀ v, rdeg M D v ≤ 6)
    {W : B} (hW : ∀ v ∈ W, rdeg M A v = 6) (hne : W.Nonempty) :
    ∃ v ∈ W, ((remaining M A).filter fun e => v ∈ e ∧ e ⊆ W).card ≤ 1 := by
  by_contra! hge2
  let E := remaining M A
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hdegW (v : V) (hv : v ∈ W) : 2 ≤ (nb E v ∩ W).card := by
    have heq : (nb E v ∩ W).card = (E.filter fun e => v ∈ e ∧ e ⊆ W).card := by
      refine card_bij (fun w _ => ({v, w} : B)) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwE, hwW⟩ := mem_inter.mp hw
        refine mem_filter.mpr ⟨mem_nb.mp hwE, by simp, fun z hz => ?_⟩
        rcases (show z = v ∨ z = w by simpa using hz) with rfl | rfl <;> assumption
      · intro w1 h1 w2 h2 heq
        have hne1 : w1 ≠ v := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1).symm
        have hm : w1 ∈ ({v, w2} : B) := heq ▸ (by simp : w1 ∈ ({v, w1} : B))
        exact (show w1 = v ∨ w1 = w2 by simpa using hm).resolve_left hne1
      · intro e he
        obtain ⟨heE, hve, heW⟩ := mem_filter.mp he
        obtain ⟨w, _, rfl⟩ := ends (hrem2 e heE) hve
        exact ⟨w, mem_inter.mpr ⟨mem_nb.mpr heE, heW (by simp)⟩, rfl⟩
    rw [heq]; exact hge2 v hv
  -- Walk in W without backtracking to find a simple cycle
  have hnext_v (u v : V) (hv : v ∈ W) : ∃ w ∈ W, w ≠ u ∧ ({v, w} : B) ∈ E := by
    have h2 := hdegW v hv
    have hpos : 0 < ((nb E v ∩ W).erase u).card := by
      by_cases hu : u ∈ nb E v ∩ W
      · rw [card_erase_of_mem hu]; omega
      · rw [erase_eq_of_notMem hu]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    obtain ⟨hwu, hwI⟩ := mem_erase.mp hw
    exact ⟨w, (mem_inter.mp hwI).2, hwu, mem_nb.mp (mem_inter.mp hwI).1⟩
  choose nxt hnxt using hnext_v
  obtain ⟨v0, hv0⟩ := hne
  let v1 := nxt v0 v0 hv0
  have hv1 : v1 ∈ W := (hnxt v0 v0 hv0).1
  have he01 : ({v0, v1} : B) ∈ E := (hnxt v0 v0 hv0).2.2
  -- Build infinite sequence staying in W with ({seq n, seq (n+1)} ∈ E) and seq (n+2) ≠ seq n
  let step (p : {v : V // v ∈ W} × {v : V // v ∈ W}) : {v : V // v ∈ W} × {v : V // v ∈ W} :=
    (p.2, ⟨nxt p.1.1 p.2.1 p.2.2, (hnxt p.1.1 p.2.1 p.2.2).1⟩)
  let pairSeq (n : ℕ) := step^[n] (⟨v0, hv0⟩, ⟨v1, hv1⟩)
  let seq (n : ℕ) : {v : V // v ∈ W} := (pairSeq n).1
  have hpair_snd (n : ℕ) : (pairSeq n).2 = seq (n + 1) := by
    dsimp only [seq, pairSeq]; rw [Function.iterate_succ_apply']
  have hseq_step (n : ℕ) : seq (n + 2) = ⟨nxt (seq n).1 (seq (n + 1)).1 (seq (n + 1)).2,
      (hnxt (seq n).1 (seq (n + 1)).1 (seq (n + 1)).2).1⟩ := by
    have h1 : pairSeq (n + 1) = (seq (n + 1), ⟨nxt (seq n).1 (seq (n + 1)).1 (seq (n + 1)).2,
        (hnxt (seq n).1 (seq (n + 1)).1 (seq (n + 1)).2).1⟩) := by
      dsimp only [pairSeq]; rw [Function.iterate_succ_apply']
      change step (pairSeq n) = _
      have hps : pairSeq n = (seq n, seq (n + 1)) := Prod.ext rfl (hpair_snd n)
      rw [hps]
    rw [← hpair_snd (n + 1), h1]
  have hseq_edge (n : ℕ) : ({(seq n).1, (seq (n + 1)).1} : B) ∈ E := by
    cases n with
    | zero => exact he01
    | succ k =>
      rw [hseq_step k]
      exact (hnxt (seq k).1 (seq (k + 1)).1 (seq (k + 1)).2).2.2
  have hseq_ne2 (n : ℕ) : (seq (n + 2)).1 ≠ (seq n).1 := by
    rw [hseq_step n]
    exact (hnxt (seq n).1 (seq (n + 1)).1 (seq (n + 1)).2).2.1
  have hseq_ne1 (n : ℕ) : (seq n).1 ≠ (seq (n + 1)).1 :=
    mem_pair_ne (mem_sdiff.mp (hseq_edge n)).1
  -- Find minimal pair (i < j) with (seq i).1 = (seq j).1
  have hex_rep : ∃ d : ℕ, ∃ i : ℕ, 1 ≤ d ∧ (seq i).1 = (seq (i + d)).1 := by
    have hcard : (range 13).card > (univ : B).card := by rw [card_range, card_univ, Fintype.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => mem_univ (seq k).1)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨b - a, a, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact heq⟩
    · exact ⟨a - b, b, by omega, by rw [Nat.add_sub_cancel' hgt.le]; exact heq.symm⟩
  let d := Nat.find hex_rep
  obtain ⟨i0, hd1, hcyc_eq⟩ := Nat.find_spec hex_rep
  have hd_min : ∀ d' < d, ∀ k, 1 ≤ d' → (seq k).1 ≠ (seq (k + d')).1 := fun d' hlt k h1 h =>
    Nat.find_min hex_rep hlt ⟨k, h1, h⟩
  have hd_ge3 : 3 ≤ d := by
    by_contra! hlt3
    rcases (show d = 1 ∨ d = 2 by omega) with hd1' | hd2'
    · exact hseq_ne1 i0 (by change (seq i0).1 = (seq (i0 + d)).1 at hcyc_eq; rw [hd1'] at hcyc_eq; exact hcyc_eq)
    · exact hseq_ne2 i0 (by change (seq i0).1 = (seq (i0 + d)).1 at hcyc_eq; rw [hd2'] at hcyc_eq; exact hcyc_eq.symm)
  -- Vertices C(t) = (seq (i0 + t)).1 for t < d are pairwise distinct!
  let C (t : ℕ) : V := (seq (i0 + t)).1
  have hC_W (t : ℕ) : C t ∈ W := (seq (i0 + t)).2
  have hC_r6 (t : ℕ) : rdeg M A (C t) = 6 := hW _ (hC_W t)
  have hC_edge (t : ℕ) : ({C t, C (t + 1)} : B) ∈ E := by
    dsimp only [C]; rw [show i0 + (t + 1) = (i0 + t) + 1 by omega]; exact hseq_edge (i0 + t)
  have hC_wrap : C d = C 0 := hcyc_eq.symm
  have hC_inj : ∀ a b, a < d → b < d → C a = C b → a = b := by
    intro a b ha hb heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hd_min (b - a) (by omega) (i0 + a) (by omega)
        (by dsimp only [C] at heq; rw [show i0 + a + (b - a) = i0 + b by omega]; exact heq)
    · exact hd_min (a - b) (by omega) (i0 + b) (by omega)
        (by dsimp only [C] at heq; rw [show i0 + b + (a - b) = i0 + a by omega]; exact heq.symm)
  -- Helper for modular arithmetic on d
  have hmod_eq (r a b : ℕ) (hr : r < d) (ha : a < d) (hb : b < d) (hm : (r + a) % d = (r + b) % d) : a = b := by
    have h1 : (r + a) % d = if r + a < d then r + a else r + a - d := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (r + b) % d = if r + b < d then r + b else r + b - d := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hm
    split_ifs at hm <;> omega
  -- Rotate cycle by any shift r < d: D(t) = C((r + t) % d)
  have hshift_edge (r t : ℕ) : ({C ((r + t) % d), C ((r + t + 1) % d)} : B) ∈ E := by
    have hdpos : 0 < d := by omega
    have hadd1 : (r + t + 1) % d = ((r + t) % d + 1) % d := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega)]
    by_cases hlast : (r + t) % d + 1 = d
    · have hnext0 : (r + t + 1) % d = 0 := by rw [hadd1, hlast, Nat.mod_self]
      have he := hC_edge ((r + t) % d)
      rw [hlast, hC_wrap] at he
      rwa [hnext0]
    · have hnext1 : (r + t + 1) % d = (r + t) % d + 1 := by
        have hlt : (r + t) % d + 1 < d := by have := Nat.mod_lt (r + t) hdpos; omega
        rw [hadd1, Nat.mod_eq_of_lt hlt]
      rw [hnext1]
      exact hC_edge ((r + t) % d)
  -- Pick shift r so that x0 (if on the cycle) is at index 0: D(0) = x0, and ∀ 1 ≤ t < d, D(t) ≠ x0!
  obtain ⟨r, hr_lt, hrest_ne⟩ : ∃ r < d, ∀ t, 1 ≤ t → t < d → C ((r + t) % d) ≠ x0 := by
    by_cases hx : ∃ r < d, C r = x0
    · obtain ⟨r, hr, hrx⟩ := hx
      refine ⟨r, hr, fun t ht1 htd heq => ?_⟩
      have hmod : (r + t) % d = (r + 0) % d := by
        rw [add_zero, Nat.mod_eq_of_lt hr]
        exact hC_inj _ _ (Nat.mod_lt _ (by omega)) hr (heq.trans hrx.symm)
      have := hmod_eq r t 0 hr htd (by omega) hmod
      omega
    · push Not at hx
      exact ⟨0, by omega, fun t _ htd => hx ((0 + t) % d) (Nat.mod_lt _ (by omega))⟩
  let D (t : ℕ) : V := C ((r + t) % d)
  have hD_r6 (t : ℕ) : rdeg M A (D t) = 6 := hC_r6 _
  have hD_edge (t : ℕ) : ({D t, D (t + 1)} : B) ∈ E := by
    dsimp only [D]; rw [show r + (t + 1) = r + t + 1 by omega]; exact hshift_edge r t
  have hD_wrap : D d = D 0 := by dsimp only [D]; rw [Nat.add_mod_right, add_zero]
  have hD_inj : ∀ a b, a < d → b < d → D a = D b → a = b := by
    intro a b ha hb heq
    have hm := hC_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
    exact hmod_eq r a b hr_lt ha hb hm
  -- Check parity of d!
  by_cases hodd : d % 2 = 1
  · -- Odd cycle: D 1, ..., D (d-1) are all ≠ x0; used alternates Pa, Pb!
    let Pa := used c A (D 1)
    let Pb := used c A (D 2)
    have h1x : D 1 ≠ x0 := hrest_ne 1 (by omega) (by omega)
    have h2x : D 2 ≠ x0 := hrest_ne 2 (by omega) (by omega)
    have h91 := rdeg_add_used_le_of_pd hM hc hA (huniq (D 1) h1x) (by omega)
    have h92 := rdeg_add_used_le_of_pd hM hc hA (huniq (D 2) h2x) (by omega)
    have h612 : 6 ≤ (used c A (D 1)).card + (used c A (D 2)).card := no_add_gt hA hmin (hD_edge 1)
    have hr1 := hD_r6 1; have hr2 := hD_r6 2
    have hPac : Pa.card = 3 := by change (used c A (D 1)).card = 3; omega
    have hPbc : Pb.card = 3 := by change (used c A (D 2)).card = 3; omega
    have hdisj : Disjoint Pa Pb := by
      have h := card_union_add_card_inter Pa Pb
      rw [no_add hA hmin (hD_edge 1), card_univ, Fintype.card_fin] at h
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have halt : ∀ t, 1 ≤ t → t < d → used c A (D t) = if t % 2 = 1 then Pa else Pb := by
      intro t ht1 htd
      induction t with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; rfl
        · have hk1 : 1 ≤ k := by omega
          have hih := ih hk1 (by omega)
          have hkx : D (k + 1) ≠ x0 := hrest_ne (k + 1) (by omega) htd
          have h9k := rdeg_add_used_le_of_pd hM hc hA (huniq (D (k + 1)) hkx) (by omega)
          have hrk := hD_r6 (k + 1)
          split_ifs at hih ⊢ with h1 h2
          · omega
          · have hsub : Pa ⊆ used c A (D (k + 1)) := fun i hi => by
              have hm : i ∈ used c A (D k) ∪ used c A (D (k + 1)) := by rw [no_add hA hmin (hD_edge k)]; exact mem_univ _
              exact (mem_union.mp hm).resolve_left (hih.symm ▸ disjoint_left.mp hdisj hi)
            exact (eq_of_subset_of_card_le hsub (by omega)).symm
          · have hsub : Pb ⊆ used c A (D (k + 1)) := fun i hi => by
              have hm : i ∈ used c A (D k) ∪ used c A (D (k + 1)) := by rw [no_add hA hmin (hD_edge k)]; exact mem_univ _
              exact (mem_union.mp hm).resolve_left (hih.symm ▸ disjoint_right.mp hdisj hi)
            exact (eq_of_subset_of_card_le hsub (by omega)).symm
          · omega
    have hlast_used : used c A (D (d - 1)) = Pb := by
      have h := halt (d - 1) (by omega) (by omega)
      rw [if_neg (by omega)] at h; exact h
    have he_d0 : ({D (d - 1), D 0} : B) ∈ E := by
      have h := hD_edge (d - 1); rw [show d - 1 + 1 = d by omega, hD_wrap] at h; exact h
    have hPb0 : Pb ⊆ used c A (D 0) := fun i hi => by
      have hm : i ∈ used c A (D 0) ∪ used c A (D 1) := by rw [no_add hA hmin (hD_edge 0)]; exact mem_univ _
      exact (mem_union.mp hm).resolve_right (disjoint_right.mp hdisj hi)
    have hPa0 : Pa ⊆ used c A (D 0) := fun i hi => by
      have hm : i ∈ used c A (D (d - 1)) ∪ used c A (D 0) := by rw [no_add hA hmin he_d0]; exact mem_univ _
      exact (mem_union.mp hm).resolve_left (hlast_used.symm ▸ disjoint_left.mp hdisj hi)
    have h6_0 : 6 ≤ (used c A (D 0)).card := by
      have h := card_le_card (union_subset hPa0 hPb0)
      rw [card_union_of_disjoint hdisj, hPac, hPbc] at h; exact h
    have h10_0 : rdeg M A (D 0) + (used c A (D 0)).card ≤ 10 := by
      by_cases h0x : D 0 = x0
      · rw [h0x]; exact rdeg_add_used_le_of_pd hM hc hA hx0_pd.le (by omega)
      · have := rdeg_add_used_le_of_pd hM hc hA (huniq (D 0) h0x) (by omega); omega
    have hr0 := hD_r6 0
    omega
  · -- Even cycle: d ≥ 4!
    by_cases hd4 : d = 4
    · by_cases h0x : D 0 = x0
      · have he30 : ({D 3, x0} : B) ∈ E := by
          have h := hD_edge 3; rw [show 3 + 1 = d by omega, hD_wrap, h0x] at h; exact h
        exact no_c4_with_x0 hM hx0_pd huniq hc hA hmin
          (hrest_ne 1 (by omega) (by omega)) (hrest_ne 2 (by omega) (by omega))
          (hrest_ne 3 (by omega) (by omega))
          (fun h => by have := hD_inj 1 3 (by omega) (by omega) h; omega)
          (h0x ▸ hD_edge 0) (hD_edge 1) (hD_edge 2) he30
          (h0x ▸ hD_r6 0) (hD_r6 1) (hD_r6 2) (hD_r6 3)
      · exact no_p4_no_x0 hM hx0_pd huniq hc hA hmin hmax0 hle6
          h0x (hrest_ne 1 (by omega) (by omega)) (hrest_ne 2 (by omega) (by omega))
          (hrest_ne 3 (by omega) (by omega))
          (fun h => by have := hD_inj 0 2 (by omega) (by omega) h; omega)
          (fun h => by have := hD_inj 1 3 (by omega) (by omega) h; omega)
          (hD_edge 0) (hD_edge 1) (hD_edge 2) (hD_r6 0) (hD_r6 1) (hD_r6 2) (hD_r6 3)
    · -- Even cycle with d ≥ 6: D 1 - D 2 - D 3 - D 4 are all ≠ x0!
      have hd6 : 6 ≤ d := by omega
      exact no_p4_no_x0 hM hx0_pd huniq hc hA hmin hmax0 hle6
        (hrest_ne 1 (by omega) (by omega)) (hrest_ne 2 (by omega) (by omega))
        (hrest_ne 3 (by omega) (by omega)) (hrest_ne 4 (by omega) (by omega))
        (fun h => by have := hD_inj 1 3 (by omega) (by omega) h; omega)
        (fun h => by have := hD_inj 2 4 (by omega) (by omega) h; omega)
        (hD_edge 1) (hD_edge 2) (hD_edge 3) (hD_r6 1) (hD_r6 2) (hD_r6 3) (hD_r6 4)

-- ============================================================
-- Section 6: Close P4.H3.R1.H1 via CanAbsorb
-- ============================================================

private lemma absorbed_eq (A : Assign) :
    (univ : Finset I).biUnion (classes A) = A.image Prod.fst := by
  ext e; simp only [mem_biUnion, mem_univ, true_and, classes, mem_image, mem_filter]
  constructor
  · rintro ⟨i, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, p, ⟨hp, rfl⟩, rfl⟩

private lemma class_mem {A : Assign} {i : I} {e : B} :
    e ∈ classes A i ↔ (e, i) ∈ A := by
  simp only [classes, mem_image, mem_filter]
  exact ⟨fun ⟨⟨_, _⟩, ⟨hA, rfl⟩, rfl⟩ => hA, fun hA => ⟨(e, i), ⟨hA, rfl⟩, rfl⟩⟩

theorem of_uniq9_paired6 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (h9 : ∃ x : Point, pairDegree M x = 9 ∧ ∀ v : Point, v ≠ x → pairDegree M v ≤ 8)
    (hpair6 : ∃ c : large M → Fin 6,
      (∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin 6, ((large M).attach.filter fun A => c A = i).card ≤ 2) :
    ∃ p : M → Fin 12, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → p A ≠ p B := by
  classical
  have heq (v : V) : pd M v = pairDegree M v := by simp only [pd, Pairs, PairDegree, filter_filter]
  obtain ⟨x0, hx0_pd', huniq'⟩ := h9
  have hx0_pd : pd M x0 = 9 := (heq x0).trans hx0_pd'
  have huniq : ∀ v, v ≠ x0 → pd M v ≤ 8 := fun v hv => (heq v).symm ▸ huniq' v hv
  obtain ⟨c, hc, hpair⟩ := hpair6
  obtain ⟨A, hA, hmin, hmax0⟩ := exists_min_phi_max_rdeg c x0
  have hle6_all : ∀ D, Valid c D → phi M D = phi M A → ∀ v, rdeg M D v ≤ 6 := fun D hD hpeq v =>
    rdeg_le_six_all hL hM hx0_pd huniq hc hpair hD (fun E hE => hpeq.symm ▸ hmin E hE) v
  exfalso
  apply QuadCore.noAbsorption hM
  have hrdeg_eq (v : V) :
      ((M.filter (fun e : Block => e.card = 2 ∧ v ∈ e)) \ univ.biUnion (classes A)).card =
        rdeg M A v := by
    rw [absorbed_eq]
    congr 1; ext e
    simp only [Pairs, remaining, mem_sdiff, mem_filter]
    tauto
  refine ⟨6, by decide, c, classes A, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he; exact (hA.1 (e, i) (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 (e, i) (class_mem.mp he) (f, i) (class_mem.mp hf)
      (fun eq => hn (congrArg Prod.fst eq))).2 rfl
  · intro T e he; exact (hA.1 (e, c T) (class_mem.mp he)).2 T rfl
  · intro v; rw [hrdeg_eq]; have := hle6_all A hA rfl v; omega
  · intro W hW hne
    have hW6 : ∀ v ∈ W, rdeg M A v = 6 := fun v hv => by
      have h := (mem_filter.mp (hW hv)).2; rw [hrdeg_eq] at h
      have hle := hle6_all A hA rfl v; omega
    obtain ⟨v, hvW, hdeg1⟩ := s6_forest hM hx0_pd huniq hc hA hmin hmax0 hle6_all hW6 hne
    refine ⟨v, hvW, ?_⟩
    rw [absorbed_eq]
    exact hdeg1

end E19H4H3H1Paired6

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro L M hL hM h9 hp6
  exact E19H4H3H1Paired6.of_uniq9_paired6 hL hM h9 hp6

import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-! Unique degree-nine vertex with non-paired six-coloring: balanced coloring, degree bounds, and absorption. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.noAbsorption CanAbsorb
  QuadFrame.linear QuadFrame.maxSize QuadFrame.budget QuadFrame.hasQuad QuadFrame.minSize
  QuadFrame.cover QuadFrame.vertexBudget
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

namespace E19H4H3H2NonPaired6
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
    {c : Paint M 6} {i j : I} (hi : csz c i ≤ 2) (hij : i ≠ j)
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
    _ ≤ 2 := hi

private lemma cover_inter_le_four {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} {i j : I} (hi : csz c i ≤ 2) (hj : csz c j ≤ 2) (hij : i ≠ j) :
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
        block_inter_cover_le hL hM hi hij (mem_filter.mp hT).2
    _ = 2 * csz c j := by simp [csz, mul_comm]
    _ ≤ 4 := by omega

private lemma pair_cov_le_16 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} {Y : B} (hY : Y.card = 7)
    {F : Finset I} (hpairF : ∀ i ∈ F, csz c i ≤ 2) (hF : F.card = 3) :
    ∑ i ∈ F, (Y ∩ cover c i).card ≤ 16 := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := card_eq_three.mp hF
  have hstep (i j : I) (hi : csz c i ≤ 2) (hj : csz c j ≤ 2) (hij : i ≠ j) :
      ((Y ∩ cover c i).card = 7 → (Y ∩ cover c j).card ≤ 4) ∧
      ((Y ∩ cover c i).card = 6 → (Y ∩ cover c j).card ≤ 5) := by
    constructor
    · intro h7
      have hsub : Y ⊆ cover c i := by
        have := eq_of_subset_of_card_le (inter_subset_left (s₁ := Y) (s₂ := cover c i)) (by omega)
        intro v hv; exact (mem_inter.mp (this ▸ hv)).2
      have hsub2 : Y ∩ cover c j ⊆ cover c i ∩ cover c j :=
        fun v hv => mem_inter.mpr ⟨hsub (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
      exact (card_le_card hsub2).trans (cover_inter_le_four hL hM hi hj hij)
    · intro h6
      have hsub2 : Y ∩ cover c j ⊆ (Y \ cover c i) ∪ (cover c i ∩ cover c j) := by
        intro v hv
        obtain ⟨hvY, hvj⟩ := mem_inter.mp hv
        by_cases hvi : v ∈ cover c i
        · exact mem_union_right _ (mem_inter.mpr ⟨hvi, hvj⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hvY, hvi⟩)
      have hsd := card_sdiff_add_card_inter Y (cover c i)
      have hle1 := (card_le_card hsub2).trans (card_union_le _ _)
      have hle4 := cover_inter_le_four hL hM hi hj hij
      omega
  have ha7 : (Y ∩ cover c a).card ≤ 7 := (card_le_card inter_subset_left).trans hY.le
  have hb7 : (Y ∩ cover c b).card ≤ 7 := (card_le_card inter_subset_left).trans hY.le
  have hd7 : (Y ∩ cover c d).card ≤ 7 := (card_le_card inter_subset_left).trans hY.le
  have hsum : ∑ i ∈ ({a, b, d} : Finset I), (Y ∩ cover c i).card =
      (Y ∩ cover c a).card + (Y ∩ cover c b).card + (Y ∩ cover c d).card := by
    rw [sum_insert (by simp [hab, had]), sum_insert (by simp [hbd]), sum_singleton]; omega
  rw [hsum]
  have ha2 : csz c a ≤ 2 := hpairF a (by simp)
  have hb2 : csz c b ≤ 2 := hpairF b (by simp)
  have hd2 : csz c d ≤ 2 := hpairF d (by simp)
  have hab' := hstep a b ha2 hb2 hab; have had' := hstep a d ha2 hd2 had
  have hba' := hstep b a hb2 ha2 hab.symm; have hbd' := hstep b d hb2 hd2 hbd
  have hda' := hstep d a hd2 ha2 had.symm; have hdb' := hstep d b hd2 hb2 hbd.symm
  omega

private lemma pair_cov_le_21 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} {Y : B} (hY : Y.card = 7)
    {F : Finset I} (hpairF : ∀ i ∈ F, csz c i ≤ 2) (hF : F.card = 4) :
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
            pair_cov_le_16 hL hM hY (fun i hi => hpairF i (erase_subset _ _ hi)) (by rw [card_erase_of_mem hj, hF])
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

private lemma rdeg_le_seven_ne_of_pair {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hpairF : ∀ i, i ∉ used c A x → csz c i ≤ 2) : rdeg M A x ≤ 7 := by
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
  have hlow7 := pair_cov_le_21 hL hM hY'7 (fun i hi => hpairF i (mem_sdiff.mp (hFsub hi)).2) hF4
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
private lemma no_rdeg7_of_P_ge7_or_Z4 {L M : S} (_hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7)
    {F : Finset I} (hFsub : F ⊆ (univ : Finset I) \ used c A x) (hF4 : F.card = 4)
    (hgoal : 7 ≤ (A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card ∨
      ((A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion
        fun p => p.1 \ nb (remaining M A) x).card = 4) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hdx := huniq x hxx0
  have h9x := rdeg_add_used_le_of_pd hM hc hA hdx (by omega)
  have hux2 : (used c A x).card ≤ 2 := by omega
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
  have hZge3_of_P7 (hP_ge7 : 7 ≤ P.card) : 3 ≤ Z.card := by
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
  change 7 ≤ P.card ∨ Z.card = 4 at hgoal
  have hsplitZ : Z.card = 4 ∨ (Z.card = 3 ∧ 7 ≤ P.card) := by
    rcases hgoal with hP7 | hZ4
    · have := hZge3_of_P7 hP7
      by_cases h4 : Z.card = 4
      · exact Or.inl h4
      · exact Or.inr ⟨by omega, hP7⟩
    · exact Or.inl hZ4
  rcases hsplitZ with hZ4 | ⟨hZ3, hP_ge7⟩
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
              -- Since {x0, b} ∈ E and |(used b) ∩ F| ≤ 1, x0 must use ≥ 3 of F, so x0 misses a color in U ⇒ Y0+Y1 ≥ deg_Y(x0) ≥ 3
              have hb_er : b ∈ Z.erase x0 := mem_erase.mpr ⟨hbx0, hbZ⟩
              have hbU : U ⊆ used c A b := fun i hi => by
                rw [hUeq] at hi; rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
                · exact (hex b hb_er).1
                · exact (hex b hb_er).2
              have hbF1 : (used c A b ∩ F).card ≤ 1 := by
                have hcu := (hz_info b hbZ).2.2.2.1 hbx0 |>.2
                have hsp := card_sdiff_add_card_inter (used c A b) U
                have h1 : used c A b \ U = used c A b ∩ F := by
                  ext i; simp only [mem_sdiff, mem_inter, U, mem_univ, true_and, not_not]
                rw [h1, inter_eq_right.mpr hbU, hU2] at hsp; omega
              have hx0F3 : 3 ≤ (used c A x0 ∩ F).card := by
                have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hb).1)
                have hsub : F ⊆ (used c A x0 ∩ F) ∪ (used c A b ∩ F) := fun i hiF => by
                  have hm : i ∈ used c A x0 ∪ used c A b := hun ▸ mem_univ i
                  rcases mem_union.mp hm with h | h
                  · exact mem_union_left _ (mem_inter.mpr ⟨h, hiF⟩)
                  · exact mem_union_right _ (mem_inter.mpr ⟨h, hiF⟩)
                have hle := (card_le_card hsub).trans (card_union_le _ _)
                rw [hF4] at hle; omega
              have hx0U1 : (used c A x0 ∩ U).card ≤ 1 := by
                have hcu := (hz_info x0 hx0Z).2.2.2.2 rfl |>.2
                have hsp := card_sdiff_add_card_inter (used c A x0) U
                have h1 : used c A x0 \ U = used c A x0 ∩ F := by
                  ext i; simp only [mem_sdiff, mem_inter, U, mem_univ, true_and, not_not]
                rw [h1] at hsp; omega
              have hx0_miss : c0 ∉ used c A x0 ∨ c1 ∉ used c A x0 := by
                by_contra! hboth
                have h2 : 2 ≤ (used c A x0 ∩ U).card := by
                  rw [← card_pair hc01]; refine card_le_card fun i hi => ?_
                  rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
                  · exact mem_inter.mpr ⟨hboth.1, hc0U⟩
                  · exact mem_inter.mpr ⟨hboth.2, hc1U⟩
                omega
              have hdegYx0_3 : 3 ≤ (nb E x0 ∩ Y).card := by
                have hdx0_le3 : (nb E x0 ∩ Z).card ≤ 3 := by
                  have hsub : nb E x0 ∩ Z ⊆ Z.erase x0 := fun w hw =>
                    mem_erase.mpr ⟨fun e => not_self_nb x0 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ (mem_inter.mp hw).1))).1), (mem_inter.mp hw).2⟩
                  exact (card_le_card hsub).trans (by rw [card_erase_of_mem hx0Z, hZ4])
                have := hdeg4 x0 hx0Z; omega
              rw [hby_sum] at hsum_main
              rcases hx0_miss with h | h
              · have := hY0_ge h; omega
              · have := hY1_ge h; omega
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

private lemma P_ge_sum_sdiff_cover {M : S} {c : Paint M 6}
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} {F : Finset I} (hFsub : F ⊆ (univ : Finset I) \ used c A x)
    (hpy_uniq : ∀ p ∈ A.filter (fun p => p.2 ∈ F ∧ (p.1 ∩ nb (remaining M A) x).Nonempty),
      ∃! y ∈ nb (remaining M A) x, y ∈ p.1) :
    ∑ i ∈ F, (nb (remaining M A) x \ cover c i).card ≤
      (A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ nb (remaining M A) x).Nonempty).card := by
  let Y := nb (remaining M A) x
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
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
    obtain ⟨y, _, huniqY⟩ := hpy_uniq _ hp1
    have hq1 : q1.2 = y := huniqY q1.2 ⟨(mem_sdiff.mp (mem_sigma.mp h1').2).1, hm1⟩
    have hq2 : q2.2 = y := huniqY q2.2 ⟨(mem_sdiff.mp (mem_sigma.mp h2').2).1, hm2⟩
    cases q1; cases q2; dsimp only at hfst hq1 hq2; subst hfst; rw [hq1, hq2]
  have hsub : Q.image (fun q => if h : q ∈ Q then f q h else (∅, 0)) ⊆ P := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := mem_image.mp hp; rw [dif_pos hq]; exact (hf q hq).1
  have hle := card_le_card hsub
  rw [card_image_of_injOn hinj, hQ] at hle
  exact hle

private lemma rdeg_le_six_ne_of_pair {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hpairF : ∀ i, i ∉ used c A x → csz c i ≤ 2) : rdeg M A x ≤ 6 := by
  by_contra! hgt
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hle7 := rdeg_le_seven_ne_of_pair hL hM hx0_pd huniq hc hA hmin hxx0 hpairF
  have hrx7 : rdeg M A x = 7 := by omega
  have hdx := huniq x hxx0
  have h9x := rdeg_add_used_le_of_pd hM hc hA hdx (by omega)
  have hFge4 : 4 ≤ ((univ : Finset I) \ used c A x).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨F, hFsub, hF4⟩ := exists_subset_card_eq hFge4
  have hY7 : (nb (remaining M A) x).card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hlow7 := pair_cov_le_21 hL hM hY7 (fun i hi => hpairF i (mem_sdiff.mp (hFsub hi)).2) hF4
  have hPge := P_ge_sum_sdiff_cover hA hmin hFsub (by
    intro p hp
    obtain ⟨hpA, hiF, y, hyp⟩ := mem_filter.mp hp
    obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
    have hix : p.2 ∉ used c A x := (mem_sdiff.mp (hFsub hiF)).2
    obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
    have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
    obtain ⟨_, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hix
    have hzY : z ∉ nb (remaining M A) x := by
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
    refine ⟨y, ⟨hyY, by simp [he]⟩, fun w ⟨hwY, hwp⟩ => ?_⟩
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_right (fun e => hzY (e ▸ hwY)))
  exact no_rdeg7_of_P_ge7_or_Z4 hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hFsub hF4 (Or.inl (by omega))

private lemma rdeg_le_six_all_of_pair {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    (hpair_free : ∀ D, Valid c D → ∀ v i, i ∉ used c D v → csz c i ≤ 2)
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
    have hcov16 := pair_cov_le_16 hL hM hY'7 (fun i hi => hpair_free A hA x0 i (mem_sdiff.mp (hFsub hi)).2) hF3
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
    have hrw_le : rdeg M A w ≤ 6 := rdeg_le_six_ne_of_pair hL hM hx0_pd huniq hc hA hmin hx0w.symm (hpair_free A hA w)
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
    have hDw_le : rdeg M D w ≤ 6 := rdeg_le_six_ne_of_pair hL hM hx0_pd huniq hc hD hminD hx0w.symm (hpair_free D hD w)
    change rdeg M D w = rdeg M A w + 1 at hDw
    omega
  · exact rdeg_le_six_ne_of_pair hL hM hx0_pd huniq hc hA hmin hv (hpair_free A hA v)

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

private lemma close_of_le_six {L M : S} (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hmax0 : ∀ D, Valid c D → phi M D = phi M A → rdeg M D x0 ≤ rdeg M A x0)
    (hle6_all : ∀ D, Valid c D → phi M D = phi M A → ∀ v, rdeg M D v ≤ 6) : False := by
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


-- ============================================================
-- Section 7: Balanced 6-coloring, global budgets, and cover mass
-- ============================================================

private abbrev Linear (E : S) := ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).card ≤ 1
private def balScore {M : S} (c : Paint M 6) : ℕ := ∑ i : I, csz c i * csz c i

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

private lemma large_quad_budget {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    2 * (Triples M).card + 3 * (M.filter fun b => b.card = 4).card ≤ 30 := by
  have hb := QuadFrame.budget hL
  have hb' : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
    convert hb using 2
  have h1 : (Triples M).card ≤ (large L).card :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  have h2 : (M.filter fun b => b.card = 4).card ≤ (L.filter fun b => b.card = 4).card :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  omega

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

private lemma sum_inter_incidence {α : Type*} [DecidableEq α] (A : Finset α) (f : α → B) (Y : B) :
    ∑ a ∈ A, (f a ∩ Y).card = ∑ y ∈ Y, (A.filter (fun a => y ∈ f a)).card := by
  calc
    _ = ∑ a ∈ A, ∑ y ∈ Y, (if y ∈ f a then 1 else 0) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_boole, filter_mem_eq_inter, inter_comm]; simp
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_boole _ _

private lemma sum_pd_le {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (∑ v : V, pd M v) + 6 * (Triples M).card + 6 ≤ 132 ∧
    (∑ v : V, pd M v) + 6 * (Triples M).card + 6 * (M.filter fun b => b.card = 4).card ≤ 132 := by
  have hv (v : V) : pd M v + 2 * largeDegree L v + quadDegree L v ≤ 11 := by
    have h := QuadCore.vertexBudget hM v
    have he : pd M v = pairDegree M v := by simp only [pd, PairDegree, Pairs, filter_filter]
    omega
  have hsum : (∑ v : V, pd M v) + 2 * (∑ v : V, largeDegree L v) + ∑ v : V, quadDegree L v ≤ 132 := by
    have h1 := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hv v)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, card_univ,
      Fintype.card_fin] at h1
    omega
  let QL := L.filter fun b => b.card = 4
  have hsum_large : ∑ v : V, largeDegree L v = ∑ b ∈ large L, b.card := by
    have h := (sum_inter_incidence (large L) id (univ : B)).symm
    simp only [id, inter_univ] at h
    rw [← h]
    refine sum_congr rfl fun v _ => ?_
    simp only [largeDegree, large, filter_filter]
  have hsum_quad : ∑ v : V, quadDegree L v = 4 * QL.card := by
    have h := sum_inter_incidence QL id (univ : B)
    simp only [id, inter_univ] at h
    have h4 : ∑ b ∈ QL, b.card = 4 * QL.card := by
      calc ∑ b ∈ QL, b.card = ∑ _b ∈ QL, 4 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
        _ = 4 * QL.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [← h4, h]
    refine sum_congr rfl fun v _ => ?_
    simp only [quadDegree, QL, filter_filter]
  have hcard_ge : 3 * (large L).card + QL.card ≤ ∑ b ∈ large L, b.card := by
    have hpt (b : B) (hb : b ∈ large L) : 3 + (if b.card = 4 then 1 else 0) ≤ b.card := by
      have h3 := (mem_filter.mp hb).2
      split_ifs with h4 <;> omega
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id] at hs
    have hqeq : (large L).filter (fun b => b.card = 4) = QL := by
      ext b; simp only [QL, large, mem_filter]; constructor
      · rintro ⟨⟨hb, _⟩, h4⟩; exact ⟨hb, h4⟩
      · rintro ⟨hb, h4⟩; exact ⟨⟨hb, by omega⟩, h4⟩
    rw [hqeq] at hs; exact hs
  have hm_le : (Triples M).card ≤ (large L).card :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  have hqm_le : (M.filter fun b => b.card = 4).card ≤ QL.card :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hM))
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  have hq1 : 1 ≤ QL.card := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
  rw [hsum_large, hsum_quad] at hsum
  exact ⟨by omega, by omega⟩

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

private lemma csz_pos_of_exists_ge2 {M : S} {c : Paint M 6} (hc : Proper c)
    (hmin : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    {i₀ : I} (hge2 : 2 ≤ csz c i₀) (j : I) : 1 ≤ csz c j := by
  by_contra! h0
  obtain ⟨T, hT⟩ := card_pos.mp (show 0 < (cblk c i₀).card by change 0 < csz c i₀; omega)
  have hcT : c T = i₀ := (mem_filter.mp hT).2
  obtain ⟨U, hU, _⟩ := rebalance_one hc hmin (T := T) (j := j) (by rw [hcT]; omega)
  have hpos : 0 < csz c j := card_pos.mpr ⟨U, hU⟩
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

private lemma sum_csz_eq {M : S} (c : Paint M 6) :
    (Triples M).card = ∑ j : I, csz c j := by
  rw [← card_attach]
  have hun : (Triples M).attach = (univ : Finset I).biUnion (cblk c) := by
    ext b; simp [cblk]
  rw [hun, card_biUnion (fun a _ b _ hab => by
    change Disjoint (cblk c a) (cblk c b)
    rw [disjoint_left]; intro T hTa hTb
    exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
  rfl

private lemma sum_group_colors {α : Type*} (K : Finset α) (F : Finset I)
    (col : α → I) (w : α → ℕ) :
    ∑ i ∈ F, ∑ a ∈ K.filter (fun a => col a = i), w a =
      ∑ a ∈ K.filter (fun a => col a ∈ F), w a := by
  classical
  have hdisj : (F : Set I).PairwiseDisjoint (fun i => K.filter fun a => col a = i) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun a ha hb => hij ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hu : F.biUnion (fun i => K.filter fun a => col a = i) = K.filter fun a => col a ∈ F := by
    ext a; simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨i, hi, ha, rfl⟩; exact ⟨ha, hi⟩
    · rintro ⟨ha, hi⟩; exact ⟨col a, hi, ha, rfl⟩
  rw [← sum_biUnion hdisj, hu]

private lemma sum_choose_two_inter_le {H : Finset B} (hlin : Linear H) (Y : B) :
    ∑ b ∈ H, (b ∩ Y).card.choose 2 ≤ Y.card.choose 2 := by
  classical
  let P (A : B) := A.powersetCard 2
  have hdisj : (H : Set B).PairwiseDisjoint (fun b => P (b ∩ Y)) := by
    intro a ha b hb hab
    exact disjoint_left.mpr fun e hea heb => by
      have hae : e ⊆ a ∩ b := subset_inter ((mem_powersetCard.mp hea).1.trans inter_subset_left)
        ((mem_powersetCard.mp heb).1.trans inter_subset_left)
      have hcard := (card_le_card hae).trans (hlin a ha b hb hab)
      have h2 := (mem_powersetCard.mp hea).2
      omega
  have hsub : H.biUnion (fun b => P (b ∩ Y)) ⊆ P Y := by
    intro e he
    obtain ⟨b, _, heb⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp heb).1.trans inter_subset_right,
      (mem_powersetCard.mp heb).2⟩
  calc
    ∑ b ∈ H, (b ∩ Y).card.choose 2 = ∑ b ∈ H, (P (b ∩ Y)).card := by
      exact sum_congr rfl fun b _ => (card_powersetCard 2 (b ∩ Y)).symm
    _ = (H.biUnion fun b => P (b ∩ Y)).card := (card_biUnion hdisj).symm
    _ ≤ (P Y).card := card_le_card hsub
    _ = Y.card.choose 2 := card_powersetCard 2 Y

private lemma cover_inter_card_eq_sum {M : S} {c : Paint M 6} (hc : Proper c)
    (i : I) (Y : B) :
    (Y ∩ cover c i).card = ∑ b ∈ cblk c i, (b.1 ∩ Y).card := by
  have hun : Y ∩ cover c i = (cblk c i).biUnion (fun b => b.1 ∩ Y) := by
    ext v; simp only [cover, mem_inter, mem_biUnion]; tauto
  rw [hun, card_biUnion]
  intro a ha b hb hab
  change Disjoint _ _; rw [disjoint_left]; intro v hva hvb
  exact hc a b hab ⟨v, mem_inter.mpr ⟨(mem_inter.mp hva).1, (mem_inter.mp hvb).1⟩⟩
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

private lemma sum_cover_inter_le_mass {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) (F : Finset I) (Y : B) :
    let R := (Triples M).attach.filter (fun b => c b ∈ F)
    2 * (∑ i ∈ F, (Y ∩ cover c i).card) ≤ Y.card.choose 2 + 3 * R.card ∧
    ∑ b ∈ R, (b.1 ∩ Y).card = ∑ i ∈ F, (Y ∩ cover c i).card ∧
    ∑ b ∈ R, (b.1 ∩ Y).card.choose 2 ≤ Y.card.choose 2 := by
  let R := (Triples M).attach.filter (fun b => c b ∈ F)
  have hsum_eq : ∑ b ∈ R, (b.1 ∩ Y).card = ∑ i ∈ F, (Y ∩ cover c i).card := by
    rw [← sum_group_colors (Triples M).attach F c (fun b => (b.1 ∩ Y).card)]
    exact (sum_congr rfl fun i _ => cover_inter_card_eq_sum hc i Y).symm
  have hmass : ∑ b ∈ R, (b.1 ∩ Y).card.choose 2 ≤ Y.card.choose 2 := by
    have hlin : Linear (Triples M) :=
      fun a ha b hb hab => QuadFrame.linear hL a
        (QuadCore.subset hM (mem_filter.mp ha).1) b (QuadCore.subset hM (mem_filter.mp hb).1) hab
    have h := sum_choose_two_inter_le hlin Y
    have hs := sum_le_sum_of_subset_of_nonneg (filter_subset (fun b => c b ∈ F) (Triples M).attach)
      (fun b _ _ => Nat.zero_le ((b.1 ∩ Y).card.choose 2))
    have heq : ∑ b ∈ (Triples M).attach, (b.1 ∩ Y).card.choose 2 =
        ∑ b ∈ Triples M, (b ∩ Y).card.choose 2 :=
      sum_attach (Triples M) (fun b : B => (b ∩ Y).card.choose 2)
    exact hs.trans (heq.symm ▸ h)
  have hlin (b : ↑(Triples M)) : 2 * (b.1 ∩ Y).card ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
    have hb : (b.1 ∩ Y).card ≤ 4 := (card_le_card inter_subset_left).trans
      (QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1))
    interval_cases (b.1 ∩ Y).card <;> decide
  have htot := sum_le_sum (fun b (_ : b ∈ R) => hlin b)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hsum_eq] at htot
  exact ⟨by show 2 * ∑ i ∈ F, (Y ∩ cover c i).card ≤ Y.card.choose 2 + 3 * R.card; omega, hsum_eq, hmass⟩

-- ============================================================
-- Section 8: Close csz = 4 and prove rdeg ≤ 7 for all vertices
-- ============================================================

private lemma close_of_csz_ge_four {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    (hbal : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    {i₀ : I} (hge4 : 4 ≤ csz c i₀) : False := by
  have hpos : ∀ j : I, 1 ≤ csz c j := fun j => csz_pos_of_exists_ge2 hc hbal (i₀ := i₀) (by omega) j
  -- cover c i₀ = univ and csz c i₀ = 4
  have hcov_card : 3 * csz c i₀ ≤ (cover c i₀).card := by
    have heq : (cover c i₀).card = ∑ b ∈ cblk c i₀, b.1.card := by
      have h := cover_inter_card_eq_sum hc i₀ (univ : B)
      simpa only [univ_inter, inter_univ] using h
    rw [heq]
    calc 3 * csz c i₀ = ∑ _b ∈ cblk c i₀, 3 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∑ b ∈ cblk c i₀, b.1.card := sum_le_sum fun b _ => (mem_filter.mp b.2).2
  have hle12 : (cover c i₀).card ≤ 12 := (card_le_univ _).trans (by simp)
  have hcsz4 : csz c i₀ = 4 := by omega
  have hcov_univ : cover c i₀ = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  -- Every csz = 1 color must be a quad (hits all 4 disjoint blocks of i₀)
  let Q1 := (univ : Finset I).filter fun j => csz c j = 1
  have hQ1_quad : Q1.card ≤ (M.filter fun b => b.card = 4).card := by
    have hpick : ∀ j ∈ Q1, ∃ b ∈ M.filter (fun b => b.card = 4), ∃ T : ↑(Triples M), T.1 = b ∧ c T = j := by
      intro j hj
      have hj1 : csz c j = 1 := (mem_filter.mp hj).2
      obtain ⟨T, hTeq⟩ := card_eq_one.mp hj1
      have hTj : c T = j := (mem_filter.mp (show T ∈ cblk c j from hTeq.symm ▸ mem_singleton_self T)).2
      have hhit : ∀ U ∈ cblk c i₀, (U.1 ∩ T.1).Nonempty := by
        intro U hU
        have hUi : c U = i₀ := (mem_filter.mp hU).2
        obtain ⟨W, hW, hUW⟩ := rebalance_one hc hbal (T := U) (j := j) (by rw [hUi, hj1, hcsz4]; omega)
        have hWT : W = T := mem_singleton.mp (hTeq ▸ hW)
        exact hWT ▸ hUW
      choose f hf using hhit
      have hTge4 : 4 ≤ T.1.card := by
        have hle : (cblk c i₀).card ≤ T.1.card := by
          refine card_le_card_of_injOn (fun U => if h : U ∈ cblk c i₀ then f U h else 0) ?_ ?_
          · intro U hU; have hU' : U ∈ cblk c i₀ := mem_coe.mp hU; simp only [hU', dite_true]
            exact (mem_inter.mp (hf U hU')).2
          · intro U1 h1 U2 h2 heq
            have h1' : U1 ∈ cblk c i₀ := mem_coe.mp h1; have h2' : U2 ∈ cblk c i₀ := mem_coe.mp h2
            simp only [h1', h2', dite_true] at heq
            by_contra hne
            exact hc U1 U2 hne ⟨f U1 h1', mem_inter.mpr ⟨(mem_inter.mp (hf U1 h1')).1,
              heq ▸ (mem_inter.mp (hf U2 h2')).1⟩⟩
              ((mem_filter.mp h1').2.trans (mem_filter.mp h2').2.symm)
        change csz c i₀ ≤ T.1.card at hle; omega
      have hTle4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
      exact ⟨T.1, mem_filter.mpr ⟨(mem_filter.mp T.2).1, by omega⟩, T, rfl, hTj⟩
    choose g hgM hT hTeq hTc using hpick
    refine card_le_card_of_injOn (fun j => if h : j ∈ Q1 then g j h else ∅) ?_ ?_
    · intro j hj; have hj' : j ∈ Q1 := mem_coe.mp hj; simp only [hj', dite_true]; exact hgM j hj'
    · intro j1 h1 j2 h2 heq
      have h1' : j1 ∈ Q1 := mem_coe.mp h1; have h2' : j2 ∈ Q1 := mem_coe.mp h2
      simp only [h1', h2', dite_true] at heq
      have hT12 : hT j1 h1' = hT j2 h2' := Subtype.ext ((hTeq j1 h1').trans (heq.trans (hTeq j2 h2').symm))
      rw [← hTc j1 h1', ← hTc j2 h2', hT12]
  -- Every j ≠ i₀ has csz c j ≤ 2
  have hother_le2 : ∀ j : I, j ≠ i₀ → csz c j ≤ 2 := by
    intro j hji
    by_contra! hge3
    have hi0_not : i₀ ∉ Q1 := fun h => by have := (mem_filter.mp h).2; omega
    have hj_not : j ∉ Q1 := fun h => by have := (mem_filter.mp h).2; omega
    have hrest : (Triples M).card ≥ 15 - Q1.card := by
      have hsum := sum_csz_eq c
      have hsplit : ∑ k : I, csz c k = csz c i₀ + csz c j +
          ∑ k ∈ ((univ : Finset I).erase i₀).erase j, csz c k := by
        rw [← add_sum_erase (univ : Finset I) (csz c) (mem_univ i₀),
          ← add_sum_erase ((univ : Finset I).erase i₀) (csz c) (mem_erase.mpr ⟨hji, mem_univ j⟩),
          add_assoc]
      let R4 := ((univ : Finset I).erase i₀).erase j
      have hR4 : R4.card = 4 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hji, mem_univ j⟩), card_erase_of_mem (mem_univ i₀),
          card_univ, Fintype.card_fin]
      have hQ1sub : Q1 ⊆ R4 := fun k hk =>
        mem_erase.mpr ⟨fun e => hj_not (e ▸ hk), mem_erase.mpr ⟨fun e => hi0_not (e ▸ hk), mem_univ k⟩⟩
      have hRsum : ∑ k ∈ R4, csz c k ≥ 2 * R4.card - Q1.card := by
        have hpt (k : I) (hk : k ∈ R4) : csz c k + (if k ∈ Q1 then 1 else 0) ≥ 2 := by
          have hk1 := hpos k
          split_ifs with hq
          · omega
          · have hne1 : csz c k ≠ 1 := fun e => hq (mem_filter.mpr ⟨mem_univ k, e⟩)
            omega
        have hs := sum_le_sum hpt
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id,
          filter_mem_eq_inter, inter_eq_right.mpr hQ1sub] at hs
        omega
      change ∑ k ∈ R4, csz c k ≥ _ at hRsum
      rw [hsum, hsplit]; change csz c i₀ + csz c j + ∑ k ∈ R4, csz c k ≥ _; omega
    have hbud := large_quad_budget hL hM
    have hlc := large_count hL hM
    omega
  -- Now i₀ ∈ used c D v for every D, v!
  have hpair_free : ∀ D, Valid c D → ∀ v i, i ∉ used c D v → csz c i ≤ 2 := by
    intro D _ v i hi
    refine hother_le2 i ?_
    intro heq; subst heq
    apply hi
    have hv : v ∈ cover c i := hcov_univ ▸ mem_univ v
    exact mem_union_left _ (mem_cover_iff.mp hv)
  obtain ⟨A, hA, hmin, hmax0⟩ := exists_min_phi_max_rdeg c x0
  have hle6_all : ∀ D, Valid c D → phi M D = phi M A → ∀ v, rdeg M D v ≤ 6 := fun D hD hpeq v =>
    rdeg_le_six_all_of_pair hL hM hx0_pd huniq hc hpair_free hD (fun E hE => hpeq.symm ▸ hmin E hE) v
  exact close_of_le_six hM hx0_pd huniq hc hA hmin hmax0 hle6_all

private lemma rdeg_le_seven_ne_gen {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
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
  have hFge5 : 5 ≤ ((univ : Finset I) \ used c A x).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨F, hFsub, hF5⟩ := exists_subset_card_eq hFge5
  let R := (Triples M).attach.filter fun b => c b ∈ F
  have hRle12 : R.card ≤ 12 := by
    have hcomp : ((univ : Finset I) \ F).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hF5]
    obtain ⟨j₀, hj₀eq⟩ := card_eq_one.mp hcomp
    have hReq : R.card = ∑ j ∈ F, csz c j := by
      have heq : R = F.biUnion (cblk c) := by ext b; simp [R, cblk]
      rw [heq, card_biUnion (fun a _ b _ hab => by
        change Disjoint (cblk c a) (cblk c b)
        rw [disjoint_left]; intro T hTa hTb
        exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    have htot := sum_csz_eq c
    have hlc := large_count hL hM
    have hspF : ∑ j : I, csz c j = (∑ j ∈ F, csz c j) + csz c j₀ := by
      rw [← sum_sdiff (subset_univ F), hj₀eq, sum_singleton, add_comm]
    have hj0pos := hpos j₀
    omega
  obtain ⟨hmass, _, _⟩ := sum_cover_inter_le_mass hL hM hc F Y
  change 2 * ∑ i ∈ F, (Y ∩ cover c i).card ≤ Y.card.choose 2 + 3 * R.card at hmass
  rw [hY8, show Nat.choose 8 2 = 28 by decide] at hmass
  have htotY : (∑ i ∈ F, (Y \ cover c i).card) + (∑ i ∈ F, (Y ∩ cover c i).card) = 40 := by
    rw [← sum_add_distrib]
    calc ∑ i ∈ F, ((Y \ cover c i).card + (Y ∩ cover c i).card)
        = ∑ _i ∈ F, 8 := sum_congr rfl fun i _ => by rw [card_sdiff_add_card_inter, hY8]
      _ = 40 := by rw [sum_const, smul_eq_mul, hF5]
  have hlow8 : 8 ≤ ∑ i ∈ F, (Y \ cover c i).card := by omega
  let W := (univ : B) \ insert x Y
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW3 : W.card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY8]
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 7 ≤ rdeg M A z := by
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
  have hPge8 : 8 ≤ P.card := by
    have hle := P_ge_sum_sdiff_cover hA hmin hFsub (by
      intro p hp
      obtain ⟨y, hy, z, hzW, he, _⟩ := hblock p hp
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
      refine ⟨y, ⟨hy, by simp [he]⟩, fun w ⟨hwY, hwp⟩ => ?_⟩
      rw [he] at hwp
      exact (show w = y ∨ w = z by simpa using hwp).resolve_right (fun e => hzY' (e ▸ hwY)))
    change ∑ i ∈ F, (Y \ cover c i).card ≤ P.card at hle
    omega
  have hPle4 : P.card ≤ 4 := by
    have hun : P ⊆ W.biUnion fun z => P.filter fun p => z ∈ p.1 := by
      intro p hp; obtain ⟨_, _, z, hzW, he, _⟩ := hblock p hp
      exact mem_biUnion.mpr ⟨z, hzW, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have h1 := (card_le_card hun).trans card_biUnion_le
    have h2 : ∑ z ∈ W, (P.filter fun p => z ∈ p.1).card ≤
        ∑ z ∈ W, (if z = x0 then 2 else 1) := by
      refine sum_le_sum fun z _ => ?_
      by_cases hne : (P.filter fun p => z ∈ p.1).Nonempty
      · obtain ⟨p, hp⟩ := hne
        obtain ⟨y, hy, w, hwW, he, hrw⟩ := hblock p (mem_filter.mp hp).1
        have hzw : z = w := by
          have h1 := (mem_filter.mp hp).2; rw [he] at h1
          have hyW : y ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hy)
          exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => hyW (e ▸ (by
            have hzw' : z ∈ W := by
              rcases (show z = y ∨ z = w by simpa using h1) with rfl | rfl
              · exact (hyW (by assumption)).elim
              · exact hwW
            exact hzw')))
        subst hzw
        have hsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun q hq =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z := card_le_card hsub
        have hspz := residual_split hA z
        split_ifs with hzx0
        · subst hzx0; omega
        · have := huniq z hzx0; omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; split_ifs <;> omega
    have h3 : ∑ z ∈ W, (if z = x0 then 2 else 1) ≤ 4 := by
      have heq : ∑ z ∈ W, (if z = x0 then 2 else 1) =
          ∑ _z ∈ W, 1 + ∑ z ∈ W, (if z = x0 then 1 else 0) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun z _ => by split_ifs <;> omega
      rw [heq, sum_const, smul_eq_mul, hW3, sum_ite_eq']
      split_ifs <;> omega
    omega
  omega

private lemma rdeg_le_seven_all_gen {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (v : V) : rdeg M A v ≤ 7 := by
  by_cases hv : v = x0
  · subst v
    by_contra! hgt
    have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
    have hsp := residual_split hA x0
    have hbd := d_bound hM x0
    have hux2 : (used c A x0).card ≤ 2 := by rw [used_card hc hA]; omega
    have hFge4 : 4 ≤ ((univ : Finset I) \ used c A x0).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨F, hFsub, hF4⟩ := exists_subset_card_eq hFge4
    have hYge8 : 8 ≤ (nb (remaining M A) x0).card := by rw [nb_card hrem2]; change 8 ≤ rdeg M A x0; omega
    obtain ⟨Y', hY'sub, hY'8⟩ := exists_subset_card_eq hYge8
    let R := (Triples M).attach.filter fun b => c b ∈ F
    have hRle11 : R.card ≤ 11 := by
      have hcomp : ((univ : Finset I) \ F).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hF4]
      obtain ⟨j0, j1, hj01, hjeq⟩ := card_eq_two.mp hcomp
      have hReq : R.card = ∑ j ∈ F, csz c j := by
        have heq : R = F.biUnion (cblk c) := by ext b; simp [R, cblk]
        rw [heq, card_biUnion (fun a _ b _ hab => by
          change Disjoint (cblk c a) (cblk c b)
          rw [disjoint_left]; intro T hTa hTb
          exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
        rfl
      have htot := sum_csz_eq c
      have hlc := large_count hL hM
      have hspF : ∑ j : I, csz c j = (∑ j ∈ F, csz c j) + (csz c j0 + csz c j1) := by
        rw [← sum_sdiff (subset_univ F), hjeq, sum_pair hj01, add_comm]
      have h0 := hpos j0; have h1 := hpos j1
      omega
    obtain ⟨hmass, _, _⟩ := sum_cover_inter_le_mass hL hM hc F Y'
    change 2 * ∑ i ∈ F, (Y' ∩ cover c i).card ≤ Y'.card.choose 2 + 3 * R.card at hmass
    rw [hY'8, show Nat.choose 8 2 = 28 by decide] at hmass
    have hex : ∃ i ∈ F, ∃ y ∈ Y', y ∉ cover c i := by
      by_contra! hall
      have h32 : ∑ i ∈ F, (Y' ∩ cover c i).card = 32 := by
        calc ∑ i ∈ F, (Y' ∩ cover c i).card
            = ∑ _i ∈ F, 8 := sum_congr rfl fun i hi => by
                rw [inter_eq_left.mpr (fun y hy => hall i hi y hy), hY'8]
          _ = 32 := by rw [sum_const, smul_eq_mul, hF4]
      omega
    obtain ⟨i, hiF, y, hyY', hyNot⟩ := hex
    have hix0 : i ∉ used c A x0 := (mem_sdiff.mp (hFsub hiF)).2
    have hyY : y ∈ nb (remaining M A) x0 := hY'sub hyY'
    have hun := no_add hA hmin (mem_nb.mp hyY)
    have hiy : i ∈ used c A y := (mem_union.mp (hun ▸ mem_univ i)).resolve_left hix0
    have hipc : i ∈ pc A y := (mem_union.mp hiy).resolve_left (fun ht => hyNot (mem_cover_iff.mpr ht))
    obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hipc
    obtain ⟨w, hyw, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp' : (({y, w} : B), i) ∈ A := by rwa [← hpe, ← hpi]
    obtain ⟨hx0w, hrw⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hix0
    have hrw_le : rdeg M A w ≤ 7 := rdeg_le_seven_ne_gen hL hM hx0_pd huniq hc hpos hA hmin hx0w.symm
    have hrx8 : rdeg M A x0 = 8 := by omega
    have hrw7 : rdeg M A w = 7 := by omega
    have hx0y : x0 ≠ y := mem_pair_ne (mem_sdiff.mp (mem_nb.mp hyY)).1
    obtain ⟨hD, hDx0, hDw, hrest⟩ := swap_rdeg hA hx0y hx0w hyw.symm hp' hix0 (mem_nb.mp hyY)
    set D := insert (({x0, y} : B), i) (A.erase (({y, w} : B), i))
    have hphiD : phi M D = phi M A := by
      have hpeq := phi_swap_eq (M := M) (A := A) (D := D) hx0w hrest
      nlinarith
    have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => hphiD.symm ▸ hmin E hE
    have hDw_le : rdeg M D w ≤ 7 := rdeg_le_seven_ne_gen hL hM hx0_pd huniq hc hpos hD hminD hx0w.symm
    omega
  · exact rdeg_le_seven_ne_gen hL hM hx0_pd huniq hc hpos hA hmin hv



-- ============================================================
-- Section 9: x0_full structure, |Y ∩ S_5| ≤ 2, |W ∩ S_6| ≤ 2, and k = 7 absorption
-- ============================================================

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

private lemma x0_full_cov {M : S} {x0 : V}
    {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hH1 : ∀ D, Valid c D → (∀ D', Valid c D' → phi M D ≤ phi M D') → ∀ v, v ≠ x0 → rdeg M D v ≤ 6)
    (hrx0 : rdeg M A x0 = 7) :
    ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i := by
  intro i hi y hy
  have hiU : i ∉ used c A x0 := (mem_sdiff.mp hi).2
  have he : ({x0, y} : B) ∈ remaining M A := mem_nb.mp hy
  have hun := no_add hA hmin he
  have hiy : i ∈ used c A y := by
    have : i ∈ used c A x0 ∪ used c A y := by rw [hun]; exact mem_univ i
    exact (mem_union.mp this).resolve_left hiU
  rw [mem_cover_iff]
  rcases mem_union.mp hiy with htc | hpc
  · exact htc
  · exfalso
    obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hpc
    obtain ⟨z, hzy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
    have hp' : (({y, z} : B), i) ∈ A := by
      have : p = ({y, z}, i) := Prod.ext hpeq hpi
      exact this ▸ hpA
    obtain ⟨hx0z, hge⟩ := swap_rdeg_ge hA hmin he hp' hiU
    have hrz6 : rdeg M A z ≤ 6 := hH1 A hA hmin z hx0z.symm
    have hrz_eq6 : rdeg M A z = 6 := by omega
    have hx0y : x0 ≠ y := mem_pair_ne (mem_sdiff.mp he).1
    obtain ⟨hD, hDx0, hDz, hrest⟩ := swap_rdeg hA hx0y hx0z hzy.symm hp' hiU he
    have hphi_eq : phi M (insert (({x0, y} : B), i) (A.erase (({y, z} : B), i))) = phi M A := by
      have h := phi_swap_eq hx0z hrest
      nlinarith
    have hDmin : ∀ D', Valid c D' → phi M (insert (({x0, y} : B), i) (A.erase (({y, z} : B), i))) ≤ phi M D' :=
      fun D' hD' => hphi_eq.symm ▸ hmin D' hD'
    have hDz6 := hH1 _ hD hDmin z hx0z.symm
    omega

private lemma x0_full_F_csz3 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} {c : Paint M 6} (hc : Proper c) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A)
    (hrx0 : rdeg M A x0 = 7)
    (hFge2 : 2 ≤ ((univ : Finset I) \ used c A x0).card)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i) :
    ∀ i ∈ (univ : Finset I) \ used c A x0,
      csz c i = 3 ∧ ∀ B ∈ cblk c i, (B.1 ∩ nb (remaining M A) x0).card ≤ 3 := by
  let Y := nb (remaining M A) x0
  let F := (univ : Finset I) \ used c A x0
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  have hB_le3 : ∀ i ∈ F, ∀ B ∈ cblk c i, (B.1 ∩ Y).card ≤ 3 := by
    intro i hi B hB
    by_contra! hge4
    have hFge2' : 2 ≤ F.card := hFge2
    have hFer : (F.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
    obtain ⟨j, hj_er⟩ := hFer
    have hjF : j ∈ F := (mem_erase.mp hj_er).2
    have hji : j ≠ i := (mem_erase.mp hj_er).1
    have hcov_j : Y ⊆ cover c j := hfull j hjF
    have hex_T : ∀ y ∈ B.1 ∩ Y, ∃ T ∈ cblk c j, y ∈ T.1 := fun y hy => by
      have hyj := mem_cover_iff.mp (hcov_j (mem_inter.mp hy).2)
      obtain ⟨T, hyT, hTj⟩ := mem_tc.mp hyj
      exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTj⟩, hyT⟩
    choose f hf_mem hfy using hex_T
    have hinj : Set.InjOn (fun y : V => if h : y ∈ B.1 ∩ Y then f y h else B) ((B.1 ∩ Y : Finset V) : Set V) := by
      intro y1 hy1 y2 hy2 heq
      have hy1' : y1 ∈ B.1 ∩ Y := hy1
      have hy2' : y2 ∈ B.1 ∩ Y := hy2
      dsimp only at heq
      rw [dif_pos hy1', dif_pos hy2'] at heq
      have hneBT : B.1 ≠ (f y1 hy1').1 := fun e => by
        have h1 := (mem_filter.mp hB).2
        have h2 := (mem_filter.mp (hf_mem y1 hy1')).2
        exact hji (h2.symm.trans ((congrArg c (Subtype.ext e)).symm.trans h1))
      have hlin := QuadFrame.linear hL B.1 (QuadCore.subset hM (mem_filter.mp B.2).1)
        (f y1 hy1').1 (QuadCore.subset hM (mem_filter.mp (f y1 hy1').2).1) hneBT
      have h1 : y1 ∈ B.1 ∩ (f y1 hy1').1 := mem_inter.mpr ⟨(mem_inter.mp hy1').1, hfy y1 hy1'⟩
      have h2 : y2 ∈ B.1 ∩ (f y1 hy1').1 := mem_inter.mpr ⟨(mem_inter.mp hy2').1, heq ▸ hfy y2 hy2'⟩
      exact Finset.card_le_one.mp hlin y1 h1 y2 h2
    have hmap : ((B.1 ∩ Y).image fun y => if h : y ∈ B.1 ∩ Y then f y h else B) ⊆ cblk c j := by
      intro T hT
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hT
      rw [dif_pos hy]; exact hf_mem y hy
    have h4 : 4 ≤ csz c j := by
      have h1 := card_le_card hmap
      rw [card_image_of_injOn hinj] at h1
      change _ ≤ csz c j at h1; omega
    have := hcsz3 j; omega
  intro i hi
  refine ⟨?_, hB_le3 i hi⟩
  have hcov_i : Y ⊆ cover c i := hfull i hi
  have hY_eq : Y = Y ∩ cover c i := (inter_eq_left.mpr hcov_i).symm
  have hsum := cover_inter_card_eq_sum hc i Y
  rw [← hY_eq, hY7] at hsum
  have hle : ∑ B ∈ cblk c i, (B.1 ∩ Y).card ≤ ∑ _B ∈ cblk c i, 3 :=
    sum_le_sum fun B hB => hB_le3 i hi B hB
  rw [sum_const, smul_eq_mul] at hle
  have h3 := hcsz3 i
  change csz c i * 3 ≥ _ at hle
  omega

private lemma x0_full_W_decomp {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hrx0 : rdeg M A x0 = 7)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i) :
    let E := remaining M A
    let Y := nb E x0
    let W := (univ : B) \ insert x0 Y
    let U := used c A x0
    ∃ (B0 : ↑(Triples M)) (w1 w2 w3 w4 : V) (u0 u1 u2 : I),
      x0 ∈ B0.1 ∧ B0.1 = {x0, w1, w2} ∧ c B0 = u0 ∧
      (({x0, w3} : B), u1) ∈ A ∧ (({x0, w4} : B), u2) ∈ A ∧
      W = {w1, w2, w3, w4} ∧ U = {u0, u1, u2} ∧
      w1 ≠ w2 ∧ w1 ≠ w3 ∧ w1 ≠ w4 ∧ w2 ≠ w3 ∧ w2 ≠ w4 ∧ w3 ≠ w4 ∧
      u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧
      U.card = 3 ∧ ((univ : Finset I) \ U).card = 3 ∧ W.card = 4 := by
  intro E Y W U
  let F := (univ : Finset I) \ U
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  have hx0Y : x0 ∉ Y := fun h => not_self_nb x0 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hx0Y, hY7]
  have hdbq := d_bound_quad hM x0
  have hsp := residual_split hA x0
  have hac2 : ac A x0 = 2 := by omega
  have htd_le1 : td M x0 ≤ 1 := by omega
  have huc : U.card = td M x0 + ac A x0 := used_card hc hA x0
  have htd1 : td M x0 = 1 := by
    by_contra hne
    have htd0 : td M x0 = 0 := by omega
    have hU2 : U.card = 2 := by omega
    have hF4 : F.card = 4 := by
      rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU2]
    have hF3 := x0_full_F_csz3 hL hM hc hcsz3 hA hrx0 (show 2 ≤ F.card by omega) hfull
    have htot := sum_csz_eq c
    have hsp_s := sum_sdiff (subset_univ F) (f := csz c)
    have hcomp : (univ : Finset I) \ F = U := by ext j; simp [F]
    rw [hcomp] at hsp_s
    have hFsum : ∑ j ∈ F, csz c j = 12 := by
      calc ∑ j ∈ F, csz c j = ∑ _j ∈ F, 3 := sum_congr rfl fun j hj => (hF3 j hj).1
        _ = 12 := by rw [sum_const, smul_eq_mul, hF4]
    have hUsum : 2 ≤ ∑ j ∈ U, csz c j := by
      calc 2 = ∑ _j ∈ U, 1 := by rw [sum_const, smul_eq_mul, mul_one, hU2]
        _ ≤ ∑ j ∈ U, csz c j := sum_le_sum fun j _ => hpos j
    have hlc := large_count hL hM
    rw [hFsum] at hsp_s
    have htot2 : (Triples M).card = ∑ x ∈ U, csz c x + 12 := htot.trans hsp_s.symm
    omega
  have hU3 : U.card = 3 := by omega
  have hF3 : F.card = 3 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU3]
  have hq0 : (M.filter fun b => b.card = 4 ∧ x0 ∈ b).card = 0 := by omega
  obtain ⟨B0, hB0_eq⟩ := card_eq_one.mp (show (ti (M := M) x0).card = 1 by rw [ti_card]; exact htd1)
  have hB0_mem : B0 ∈ ti (M := M) x0 := hB0_eq ▸ mem_singleton_self B0
  have hx0B0 : x0 ∈ B0.1 := (mem_filter.mp hB0_mem).2
  have hB0_3 : B0.1.card = 3 := by
    have h3 := (mem_filter.mp B0.2).2
    have h4 := QuadFrame.maxSize hL B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
    have hne4 : B0.1.card ≠ 4 := fun h => by
      have : 0 < (M.filter fun b => b.card = 4 ∧ x0 ∈ b).card :=
        card_pos.mpr ⟨B0.1, mem_filter.mpr ⟨(mem_filter.mp B0.2).1, h, hx0B0⟩⟩
      omega
    omega
  have hB0er2 : (B0.1.erase x0).card = 2 := by rw [card_erase_of_mem hx0B0, hB0_3]
  obtain ⟨w1, w2, hw12, hB0er_eq⟩ := card_eq_two.mp hB0er2
  have hB0_eq_set : B0.1 = {x0, w1, w2} := by
    rw [← insert_erase hx0B0, hB0er_eq]
  have hw1x0 : w1 ≠ x0 := (mem_erase.mp (hB0er_eq ▸ mem_insert_self w1 {w2})).1
  have hw2x0 : w2 ≠ x0 := (mem_erase.mp (hB0er_eq ▸ mem_insert_of_mem (mem_singleton_self w2))).1
  have hw1B0 : w1 ∈ B0.1 := by simp [hB0_eq_set]
  have hw2B0 : w2 ∈ B0.1 := by simp [hB0_eq_set]
  have hw1W : w1 ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hw1x0, false_or]
    intro hY; exact lin_disj_pair_triple hL hM hw1x0.symm hx0B0 hw1B0 (mem_sdiff.mp (mem_nb.mp hY)).1⟩
  have hw2W : w2 ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hw2x0, false_or]
    intro hY; exact lin_disj_pair_triple hL hM hw2x0.symm hx0B0 hw2B0 (mem_sdiff.mp (mem_nb.mp hY)).1⟩
  obtain ⟨p1, p2, hp12, hai_eq⟩ := card_eq_two.mp (show (ai A x0).card = 2 from hac2)
  have hp1_ai : p1 ∈ ai A x0 := hai_eq ▸ mem_insert_self p1 {p2}
  have hp2_ai : p2 ∈ ai A x0 := hai_eq ▸ mem_insert_of_mem (mem_singleton_self p2)
  have hp1A : p1 ∈ A := (mem_filter.mp hp1_ai).1
  have hp2A : p2 ∈ A := (mem_filter.mp hp2_ai).1
  have hx0p1 : x0 ∈ p1.1 := (mem_filter.mp hp1_ai).2
  have hx0p2 : x0 ∈ p2.1 := (mem_filter.mp hp2_ai).2
  obtain ⟨w3, hw3x0, hp1_eq⟩ := ends (pair2 (hA.1 p1 hp1A).1) hx0p1
  obtain ⟨w4, hw4x0, hp2_eq⟩ := ends (pair2 (hA.1 p2 hp2A).1) hx0p2
  have hp1_mem : (({x0, w3} : B), p1.2) ∈ A := by
    have : p1 = ({x0, w3}, p1.2) := Prod.ext hp1_eq rfl
    exact this ▸ hp1A
  have hp2_mem : (({x0, w4} : B), p2.2) ∈ A := by
    have : p2 = ({x0, w4}, p2.2) := Prod.ext hp2_eq rfl
    exact this ▸ hp2A
  have hw3W : w3 ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hw3x0, false_or]
    intro hY; exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨p1, hp1A, hp1_eq⟩)⟩
  have hw4W : w4 ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hw4x0, false_or]
    intro hY; exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨p2, hp2A, hp2_eq⟩)⟩
  have hw34 : w3 ≠ w4 := fun e => (hA.2 p1 hp1A p2 hp2A hp12).1 (hp1_eq.trans (e ▸ hp2_eq.symm))
  have hw13 : w1 ≠ w3 := fun e => lin_disj_pair_triple hL hM hw3x0.symm hx0B0 (e ▸ hw1B0) (hp1_eq ▸ (hA.1 p1 hp1A).1)
  have hw23 : w2 ≠ w3 := fun e => lin_disj_pair_triple hL hM hw3x0.symm hx0B0 (e ▸ hw2B0) (hp1_eq ▸ (hA.1 p1 hp1A).1)
  have hw14 : w1 ≠ w4 := fun e => lin_disj_pair_triple hL hM hw4x0.symm hx0B0 (e ▸ hw1B0) (hp2_eq ▸ (hA.1 p2 hp2A).1)
  have hw24 : w2 ≠ w4 := fun e => lin_disj_pair_triple hL hM hw4x0.symm hx0B0 (e ▸ hw2B0) (hp2_eq ▸ (hA.1 p2 hp2A).1)
  have hWeq : W = {w1, w2, w3, w4} := (eq_of_subset_of_card_le (by
    intro v hv; rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hv) with rfl | rfl | rfl | rfl <;> assumption)
    (by
      rw [card_insert_of_notMem (by simp [hw12, hw13, hw14]),
        card_insert_of_notMem (by simp [hw23, hw24]), card_pair hw34, hW4])).symm
  have hu01 : c B0 ≠ p1.2 := fun e => disjoint_left.mp ((hA.1 p1 hp1A).2 B0 e) hx0B0 hx0p1
  have hu02 : c B0 ≠ p2.2 := fun e => disjoint_left.mp ((hA.1 p2 hp2A).2 B0 e) hx0B0 hx0p2
  have hu12 : p1.2 ≠ p2.2 := fun e => disjoint_left.mp ((hA.2 p1 hp1A p2 hp2A hp12).2 e) hx0p1 hx0p2
  have hUeq : U = {c B0, p1.2, p2.2} := (eq_of_subset_of_card_le (by
    intro i hi; rcases (show i = c B0 ∨ i = p1.2 ∨ i = p2.2 by simpa using hi) with rfl | rfl | rfl
    · exact mem_union_left _ (mem_tc.mpr ⟨B0, hx0B0, rfl⟩)
    · exact mem_union_right _ (mem_pc.mpr ⟨p1, hp1A, hx0p1, rfl⟩)
    · exact mem_union_right _ (mem_pc.mpr ⟨p2, hp2A, hx0p2, rfl⟩))
    (by rw [card_insert_of_notMem (by simp [hu01, hu02]), card_pair hu12, hU3])).symm
  exact ⟨B0, w1, w2, w3, w4, c B0, p1.2, p2.2, hx0B0, hB0_eq_set, rfl, hp1_mem, hp2_mem,
    hWeq, hUeq, hw12, hw13, hw14, hw23, hw24, hw34, hu01, hu02, hu12, hU3, hF3, hW4⟩

private lemma x0_full_exists_T_in_Y {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hrx0 : rdeg M A x0 = 7)
    (hF3 : ((univ : Finset I) \ used c A x0).card = 3)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i)
    (hFcsz3 : ∀ i ∈ (univ : Finset I) \ used c A x0,
      csz c i = 3 ∧ ∀ B ∈ cblk c i, (B.1 ∩ nb (remaining M A) x0).card ≤ 3) :
    ∃ i0 ∈ (univ : Finset I) \ used c A x0,
      ∃ T ∈ cblk c i0, T.1 ⊆ nb (remaining M A) x0 ∧ T.1.card = 3 := by
  let Y := nb (remaining M A) x0
  let F := (univ : Finset I) \ used c A x0
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  have hU3 : (used c A x0).card = 3 := by
    have h1 := card_sdiff_of_subset (subset_univ (used c A x0))
    have h2 : (used c A x0).card ≤ 6 := by simpa using card_le_univ (used c A x0)
    rw [card_univ, Fintype.card_fin, hF3] at h1; omega
  have hm_ge12 : 12 ≤ (Triples M).card := by
    have htot := sum_csz_eq c
    have hsp := sum_sdiff (subset_univ F) (f := csz c)
    have hcomp : (univ : Finset I) \ F = used c A x0 := by ext j; simp [F]
    rw [hcomp] at hsp
    have hFsum : ∑ j ∈ F, csz c j = 9 := by
      calc ∑ j ∈ F, csz c j = ∑ _j ∈ F, 3 := sum_congr rfl fun j hj => (hFcsz3 j hj).1
        _ = 9 := by rw [sum_const, smul_eq_mul, hF3]
    have hUsum : 3 ≤ ∑ j ∈ used c A x0, csz c j := by
      calc 3 = ∑ _j ∈ used c A x0, 1 := by rw [sum_const, smul_eq_mul, mul_one, hU3]
        _ ≤ ∑ j ∈ used c A x0, csz c j := sum_le_sum fun j _ => hpos j
    rw [hFsum] at hsp
    have htot2 : (Triples M).card = ∑ x ∈ used c A x0, csz c x + 9 := htot.trans hsp.symm
    omega
  have hq_le2 : (M.filter fun b => b.card = 4).card ≤ 2 := by
    have := large_quad_budget hL hM; omega
  have hex_noq : ∃ i0 ∈ F, ∀ B ∈ cblk c i0, B.1.card = 3 := by
    by_contra! hall
    choose f hf_mem hf_ne using hall
    have hf4 : ∀ i (hi : i ∈ F), (f i hi).1.card = 4 := fun i hi => by
      have h3 := (mem_filter.mp (f i hi).2).2
      have h4 := QuadFrame.maxSize hL (f i hi).1 (QuadCore.subset hM (mem_filter.mp (f i hi).2).1)
      have := hf_ne i hi; omega
    have hsub : (F.attach.image fun i => (f i.1 i.2).1) ⊆ M.filter fun b => b.card = 4 := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp (f i.1 i.2).2).1, hf4 i.1 i.2⟩
    have hinj : Set.InjOn (fun i : {x // x ∈ F} => (f i.1 i.2).1) (F.attach : Set {x // x ∈ F}) := by
      intro a _ b _ heq
      have h1 := (mem_filter.mp (hf_mem a.1 a.2)).2
      have h2 := (mem_filter.mp (hf_mem b.1 b.2)).2
      exact Subtype.ext (h1.symm.trans ((congrArg c (Subtype.ext heq)).trans h2))
    have hle := card_le_card hsub
    rw [card_image_of_injOn hinj, card_attach, hF3] at hle; omega
  obtain ⟨i0, hi0F, hi0_3⟩ := hex_noq
  have hcov := hfull i0 hi0F
  have hY_eq : Y = Y ∩ cover c i0 := (inter_eq_left.mpr hcov).symm
  have hsum := cover_inter_card_eq_sum hc i0 Y
  rw [← hY_eq, hY7] at hsum
  have hex3 : ∃ T ∈ cblk c i0, (T.1 ∩ Y).card = 3 := by
    by_contra! hle2
    have hsum_le : ∑ B ∈ cblk c i0, (B.1 ∩ Y).card ≤ ∑ _B ∈ cblk c i0, 2 :=
      sum_le_sum fun B hB => by
        have h3 : (B.1 ∩ Y).card ≤ 3 := (hFcsz3 i0 hi0F).2 B hB
        have hne := hle2 B hB; omega
    rw [sum_const, smul_eq_mul] at hsum_le
    have := (hFcsz3 i0 hi0F).1
    change _ ≤ csz c i0 * 2 at hsum_le; omega
  obtain ⟨T, hTmem, hTY3⟩ := hex3
  have hT3 : T.1.card = 3 := hi0_3 T hTmem
  have hTeq : T.1 ∩ Y = T.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact ⟨i0, hi0F, T, hTmem, hTeq ▸ inter_subset_right, hT3⟩

private lemma x0_full_Y_deg_U_bound {L M : S} (hM : QuadCore L M)
    {x0 : V} {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hF3 : ((univ : Finset I) \ used c A x0).card = 3)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i) :
    let E := remaining M A
    let Y := nb E x0
    let W := (univ : B) \ insert x0 Y
    let U := used c A x0
    ∀ y ∈ Y, (nb E y ∩ W).card + (used c A y ∩ U).card + (tc c y ∩ U).card ≤ 4 := by
  intro E Y W U y hy
  let F := (univ : Finset I) \ U
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hF_sub_tc : F ⊆ tc c y := fun i hi => mem_cover_iff.mp (hfull i hi hy)
  have htc_split : tc c y = F ∪ (tc c y ∩ U) := by
    ext i; simp only [mem_union, mem_inter, F, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hi; by_cases h : i ∈ U; exact Or.inr ⟨hi, h⟩; exact Or.inl h
    · rintro (h | ⟨h, _⟩); exact hF_sub_tc (mem_sdiff.mpr ⟨mem_univ _, h⟩); exact h
  have hdisj_FU : Disjoint F (tc c y ∩ U) :=
    disjoint_left.mpr fun i hi1 hi2 => (mem_sdiff.mp hi1).2 (mem_inter.mp hi2).2
  have htd_eq : td M y = 3 + (tc c y ∩ U).card := by
    have h1 := tc_card hc y
    rw [htc_split, card_union_of_disjoint hdisj_FU, hF3] at h1; exact h1.symm
  have hpc_sub_U : pc A y ⊆ U := fun i hi => by
    by_contra hiU
    have hiF : i ∈ F := mem_sdiff.mpr ⟨mem_univ _, hiU⟩
    have hitc : i ∈ tc c y := hF_sub_tc hiF
    obtain ⟨T, hyT, hTi⟩ := mem_tc.mp hitc
    obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hi
    exact disjoint_left.mp ((hA.1 p hpA).2 T (hTi.trans hpi.symm)) hyT hyp
  have hdisj_tp : Disjoint (tc c y ∩ U) (pc A y) := disjoint_left.mpr fun i h1 h2 => by
    obtain ⟨T, hyT, hTi⟩ := mem_tc.mp (mem_inter.mp h1).1
    obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp h2
    exact disjoint_left.mp ((hA.1 p hpA).2 T (hTi.trans hpi.symm)) hyT hyp
  have husedU_eq : used c A y ∩ U = (tc c y ∩ U) ∪ pc A y := by
    ext i; simp only [used, mem_inter, mem_union]
    constructor
    · rintro ⟨h1 | h2, hiU⟩
      · exact Or.inl ⟨h1, hiU⟩
      · exact Or.inr h2
    · rintro (⟨h1, hiU⟩ | h2)
      · exact ⟨Or.inl h1, hiU⟩
      · exact ⟨Or.inr h2, hpc_sub_U h2⟩
  have husedU_card : (used c A y ∩ U).card = (tc c y ∩ U).card + ac A y := by
    rw [husedU_eq, card_union_of_disjoint hdisj_tp, pc_card hA y]
  have hx0_nb : x0 ∈ nb E y := by rw [mem_nb, pair_comm]; exact mem_nb.mp hy
  have hx0_notW : x0 ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hrdeg_ge : 1 + (nb E y ∩ W).card ≤ rdeg M A y := by
    have hsub : insert x0 (nb E y ∩ W) ⊆ nb E y := insert_subset hx0_nb inter_subset_left
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hx0_notW (mem_inter.mp h).2), nb_card hrem2] at hle
    change (nb E y ∩ W).card + 1 ≤ rdeg M A y at hle; omega
  have hdb := d_bound hM y
  have hsp := residual_split hA y
  omega

private lemma x0_full_used_le_of_rdeg {L M : S} (hM : QuadCore L M)
    {x0 : V} (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) :
    (∀ v, v ≠ x0 → rdeg M A v = 6 → td M v ≤ 2 ∧ (used c A v).card ≤ 3) ∧
    (∀ v, v ≠ x0 → rdeg M A v = 5 → (used c A v).card ≤ 4) := by
  constructor
  · intro v hvx0 hr6
    have hpd8 := huniq v hvx0
    have hdb := d_bound hM v
    have hsp := residual_split hA v
    have huc := used_card hc hA v
    have htd2 : td M v ≤ 2 := by omega
    refine ⟨htd2, ?_⟩
    by_cases htd0 : td M v = 0
    · have := hdb; omega
    · by_cases htd1 : td M v = 1 <;> omega
  · intro v hvx0 hr5
    have hpd8 := huniq v hvx0
    have hdb := d_bound hM v
    have hsp := residual_split hA v
    have huc := used_card hc hA v
    by_cases htd0 : td M v = 0 <;> omega

private lemma x0_full_Y_s5_info {L M : S} (hM : QuadCore L M)
    {x0 : V} {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hF3 : ((univ : Finset I) \ used c A x0).card = 3)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i)
    {y : V} (hy : y ∈ nb (remaining M A) x0) (hry5 : rdeg M A y = 5) :
    used c A y = (univ : Finset I) \ used c A x0 ∧
    td M y = 3 ∧ pd M y = 5 ∧ ac A y = 0 ∧
    (M.filter fun b => b.card = 4 ∧ y ∈ b).card = 0 := by
  let F := (univ : Finset I) \ used c A x0
  have hF_sub : F ⊆ tc c y := fun i hi => mem_cover_iff.mp (hfull i hi hy)
  have htd_ge3 : 3 ≤ td M y := by
    rw [← tc_card hc y]; exact hF3 ▸ card_le_card hF_sub
  have hdbq := d_bound_quad hM y
  have hsp := residual_split hA y
  have htd3 : td M y = 3 := by omega
  have hpd5 : pd M y = 5 := by omega
  have hac0 : ac A y = 0 := by omega
  have hq0 : (M.filter fun b => b.card = 4 ∧ y ∈ b).card = 0 := by omega
  have hpc0 : pc A y = ∅ := card_eq_zero.mp (by rw [pc_card hA y]; exact hac0)
  have htc_eq : tc c y = F := (eq_of_subset_of_card_le hF_sub (by rw [tc_card hc y, htd3, hF3])).symm
  have hused_eq : used c A y = F := by simp [used, htc_eq, hpc0]
  exact ⟨hused_eq, htd3, hpd5, hac0, hq0⟩

private lemma x0_full_disj_nbY_of_s6W_edge {L M : S} (hM : QuadCore L M)
    {x0 : V} (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hF3 : ((univ : Finset I) \ used c A x0).card = 3)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i)
    {wa wb : V} (hwa : wa ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hwb : wb ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hrwa : rdeg M A wa = 6) (hrwb : rdeg M A wb = 6)
    (he : ({wa, wb} : B) ∈ remaining M A) :
    Disjoint (nb (remaining M A) wa ∩ nb (remaining M A) x0)
      (nb (remaining M A) wb ∩ nb (remaining M A) x0) := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let U := used c A x0
  have hwax0 : wa ≠ x0 := fun e => (mem_sdiff.mp hwa).2 (e ▸ mem_insert_self _ _)
  have hwbx0 : wb ≠ x0 := fun e => (mem_sdiff.mp hwb).2 (e ▸ mem_insert_self _ _)
  have hwab : wa ≠ wb := mem_pair_ne (mem_sdiff.mp he).1
  have hUa := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wa hwax0 hrwa).2
  have hUb := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wb hwbx0 hrwb).2
  have hun_ab := no_add hA hmin he
  have hdisj_ab : Disjoint (used c A wa) (used c A wb) := by
    have hcard := card_union_add_card_inter (used c A wa) (used c A wb)
    rw [hun_ab, card_univ, Fintype.card_fin] at hcard
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  rw [disjoint_left]
  intro y hya hyb
  have hyY : y ∈ Y := (mem_inter.mp hya).2
  have hea : ({wa, y} : B) ∈ E := mem_nb.mp (mem_inter.mp hya).1
  have heb : ({wb, y} : B) ∈ E := mem_nb.mp (mem_inter.mp hyb).1
  have hU_sub : U ⊆ used c A y := fun u hu => by
    by_cases hua : u ∈ used c A wa
    · have hub : u ∉ used c A wb := disjoint_left.mp hdisj_ab hua
      have : u ∈ used c A wb ∪ used c A y := by rw [no_add hA hmin heb]; exact mem_univ u
      exact (mem_union.mp this).resolve_left hub
    · have : u ∈ used c A wa ∪ used c A y := by rw [no_add hA hmin hea]; exact mem_univ u
      exact (mem_union.mp this).resolve_left hua
  have hU3 : U.card = 3 := by
    have h1 := card_sdiff_of_subset (subset_univ U)
    have h2 : U.card ≤ 6 := by simpa using card_le_univ U
    rw [card_univ, Fintype.card_fin, hF3] at h1; omega
  have husedU3 : (used c A y ∩ U).card = 3 := by
    rw [inter_eq_right.mpr hU_sub]; exact hU3
  have hnbW2 : 2 ≤ (nb E y ∩ W).card := by
    have hsub : ({wa, wb} : B) ⊆ nb E y ∩ W := by
      intro v hv; rcases (show v = wa ∨ v = wb by simpa using hv) with h | h
      · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm wa y ▸ hea), hwa⟩
      · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm wb y ▸ heb), hwb⟩
    have := card_le_card hsub; rw [card_pair hwab] at this; exact this
  have hbd : (nb E y ∩ W).card + (used c A y ∩ U).card + (tc c y ∩ U).card ≤ 4 :=
    x0_full_Y_deg_U_bound hM hc hA hF3 hfull y hyY
  omega

private lemma x0_full_even_pc_cover {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {u : I} {S_cov : B}
    (hcov : ∀ v ∈ S_cov, u ∈ pc A v)
    (hclosed : ∀ p ∈ A, p.2 = u → (p.1 ∩ S_cov).Nonempty → p.1 ⊆ S_cov) :
    Even S_cov.card := by
  let Au := A.filter fun p => p.2 = u ∧ p.1 ⊆ S_cov
  have hbi : Au.biUnion Prod.fst = S_cov := by
    ext v; simp only [mem_biUnion, Au, mem_filter]
    constructor
    · rintro ⟨p, ⟨_, _, hsub⟩, hvp⟩; exact hsub hvp
    · intro hv
      obtain ⟨p, hpA, hvp, hpu⟩ := mem_pc.mp (hcov v hv)
      exact ⟨p, ⟨hpA, hpu, hclosed p hpA hpu ⟨v, mem_inter.mpr ⟨hvp, hv⟩⟩⟩, hvp⟩
  have hdisj : Set.PairwiseDisjoint (Au : Set Entry) Prod.fst := by
    intro p hp q hq hne
    change Disjoint p.1 q.1
    exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).2
      ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm)
  have hcard : S_cov.card = 2 * Au.card := by
    rw [← hbi, card_biUnion hdisj]
    calc ∑ p ∈ Au, p.1.card = ∑ _p ∈ Au, 2 := sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1
      _ = 2 * Au.card := by rw [sum_const, smul_eq_mul, mul_comm]
  exact ⟨Au.card, by omega⟩


private lemma x0_full_Y_s5_le2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hrx0 : rdeg M A x0 = 7)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i) :
    ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2 := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let U := used c A x0
  let F := (univ : Finset I) \ U
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  have hx0Y : x0 ∉ Y := fun h => not_self_nb x0 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  obtain ⟨B0, w1, w2, w3, w4, u0, u1, u2, hx0B0, hB0_eq, hB0c, hp1A, hp2A,
    hWeq, hUeq, hw12, hw13, hw14, hw23, hw24, hw34, hu01, hu02, hu12, hU3, hF3, hW4⟩ :=
    x0_full_W_decomp hL hM hx0_pd hc hpos hcsz3 hA hrx0 hfull
  change W = {w1, w2, w3, w4} at hWeq; change U = {u0, u1, u2} at hUeq
  change U.card = 3 at hU3; change F.card = 3 at hF3; change W.card = 4 at hW4
  have hu0U : u0 ∈ U := by rw [hUeq]; simp
  have hu1U : u1 ∈ U := by rw [hUeq]; simp
  have hu2U : u2 ∈ U := by rw [hUeq]; simp
  have hw1W : w1 ∈ W := by rw [hWeq]; simp
  have hw2W : w2 ∈ W := by rw [hWeq]; simp
  have hw3W : w3 ∈ W := by rw [hWeq]; simp
  have hw4W : w4 ∈ W := by rw [hWeq]; simp
  have hWx0 : ∀ w ∈ W, w ≠ x0 := fun w hw e => (mem_sdiff.mp hw).2 (e ▸ mem_insert_self _ _)
  have hWY : ∀ w ∈ W, w ∉ Y := fun w hw hY => (mem_sdiff.mp hw).2 (mem_insert_of_mem hY)
  by_contra! hgt2
  let Y5 := Y.filter fun y => rdeg M A y = 5
  have hY5_gt2 : 2 < Y5.card := hgt2
  obtain ⟨y1, hy1_5⟩ := card_pos.mp (show 0 < Y5.card by omega)
  obtain ⟨y2, hy2_er⟩ := card_pos.mp (show 0 < (Y5.erase y1).card by rw [card_erase_of_mem hy1_5]; omega)
  have hy21 : y2 ≠ y1 := (mem_erase.mp hy2_er).1
  have hy2_5 : y2 ∈ Y5 := (mem_erase.mp hy2_er).2
  obtain ⟨y3, hy3_er⟩ := card_pos.mp (show 0 < ((Y5.erase y1).erase y2).card by
    rw [card_erase_of_mem hy2_er, card_erase_of_mem hy1_5]; omega)
  have hy32 : y3 ≠ y2 := (mem_erase.mp hy3_er).1
  have hy31 : y3 ≠ y1 := (mem_erase.mp (mem_erase.mp hy3_er).2).1
  have hy3_5 : y3 ∈ Y5 := (mem_erase.mp (mem_erase.mp hy3_er).2).2
  let S3 : B := {y1, y2, y3}
  have hS3_card : S3.card = 3 := by
    rw [card_insert_of_notMem (by simp [hy21.symm, hy31.symm]), card_pair hy32.symm]
  have hS3_sub : S3 ⊆ Y5 := fun y hy => by
    rcases (show y = y1 ∨ y = y2 ∨ y = y3 by simpa [S3] using hy) with rfl | rfl | rfl <;> assumption
  have hS3_Y : S3 ⊆ Y := fun y hy => (mem_filter.mp (hS3_sub hy)).1
  have hS3_info : ∀ y ∈ S3, used c A y = F ∧ td M y = 3 ∧ pd M y = 5 ∧ ac A y = 0 ∧
      (M.filter fun b => b.card = 4 ∧ y ∈ b).card = 0 := fun y hy =>
    x0_full_Y_s5_info hM hc hA hF3 hfull (mem_filter.mp (hS3_sub hy)).1 (mem_filter.mp (hS3_sub hy)).2
  have hS3_part : ∀ y ∈ S3, ∀ v : V, v ≠ y → ({y, v} : B) ∈ E ∨ ∃ T : ↑(Triples M), y ∈ T.1 ∧ v ∈ T.1 := by
    intro y hy v hvy
    obtain ⟨_, htd, hpd, hac0, hq0⟩ := hS3_info y hy
    rcases full_partition_of_tight hL hM (by omega) hq0 v hvy with hP | hT
    · left
      refine mem_sdiff.mpr ⟨hP, fun hIm => ?_⟩
      obtain ⟨p, hpA, hpeq⟩ := mem_image.mp hIm
      have : 0 < ac A y := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, hpeq ▸ by simp⟩⟩
      omega
    · exact Or.inr hT
  have hS3_indep : ∀ y ∈ S3, ∀ y' ∈ S3, ({y, y'} : B) ∉ E := fun y hy y' hy' hE => by
    have hun := no_add hA hmin hE
    have h1 := (hS3_info y hy).1
    have h2 := (hS3_info y' hy').1
    have : u0 ∈ used c A y ∪ used c A y' := by rw [hun]; exact mem_univ u0
    rw [h1, h2, union_idempotent] at this
    exact (mem_sdiff.mp this).2 hu0U
  have hS3_blk : ∀ y ∈ S3, ∀ y' ∈ S3, y ≠ y' → ∃ T : ↑(Triples M), y ∈ T.1 ∧ y' ∈ T.1 := fun y hy y' hy' hne =>
    (hS3_part y hy y' hne.symm).resolve_left (hS3_indep y hy y' hy')
  have hS3_tc : ∀ y ∈ S3, tc c y = F := fun y hy => by
    have h1 := (hS3_info y hy).1
    have hac0 := (hS3_info y hy).2.2.2.1
    have hpc0 : pc A y = ∅ := card_eq_zero.mp (by rw [pc_card hA y]; exact hac0)
    simpa [used, hpc0] using h1
  have hnoU_tc : ∀ y ∈ Y \ S3, (nb E y ∩ S3).Nonempty → ∀ u ∈ U, u ∉ tc c y := by
    intro y hy ⟨ys, hys⟩ u huU hutc
    have hyY : y ∈ Y := (mem_sdiff.mp hy).1
    have hy_nb : ({y, ys} : B) ∈ E := mem_nb.mp (mem_inter.mp hys).1
    have hysS : ys ∈ S3 := (mem_inter.mp hys).2
    have hU_sub : U ⊆ used c A y := fun u' hu' => by
      have : u' ∈ used c A y ∪ used c A ys := by rw [no_add hA hmin hy_nb]; exact mem_univ u'
      exact (mem_union.mp this).resolve_right (by rw [(hS3_info ys hysS).1]; exact fun h => (mem_sdiff.mp h).2 hu')
    have hF_sub : F ⊆ tc c y := fun i hi => mem_cover_iff.mp (hfull i hi hyY)
    have hpc_sub_U : pc A y ⊆ U := fun i hi => by
      by_contra hiU
      have hitc : i ∈ tc c y := hF_sub (mem_sdiff.mpr ⟨mem_univ _, hiU⟩)
      obtain ⟨T, hyT, hTi⟩ := mem_tc.mp hitc
      obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hi
      exact disjoint_left.mp ((hA.1 p hpA).2 T (hTi.trans hpi.symm)) hyT hyp
    have hdisj_tp : Disjoint (tc c y ∩ U) (pc A y) := disjoint_left.mpr fun i h1 h2 => by
      obtain ⟨T, hyT, hTi⟩ := mem_tc.mp (mem_inter.mp h1).1
      obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp h2
      exact disjoint_left.mp ((hA.1 p hpA).2 T (hTi.trans hpi.symm)) hyT hyp
    have husedU_eq : used c A y ∩ U = (tc c y ∩ U) ∪ pc A y := by
      ext i; simp only [used, mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h2, hiU⟩; exact Or.inl ⟨h1, hiU⟩; exact Or.inr h2
      · rintro (⟨h1, hiU⟩ | h2); exact ⟨Or.inl h1, hiU⟩; exact ⟨Or.inr h2, hpc_sub_U h2⟩
    have husedU3 : (used c A y ∩ U).card = 3 := by rw [inter_eq_right.mpr hU_sub]; exact hU3
    have hsumU : (tc c y ∩ U).card + ac A y = 3 := by
      rw [← pc_card hA y, ← card_union_of_disjoint hdisj_tp, ← husedU_eq]; exact husedU3
    have htd_eq : td M y = 3 + (tc c y ∩ U).card := by
      have htc_sp : tc c y = F ∪ (tc c y ∩ U) := by
        ext i; simp only [mem_union, mem_inter, F, mem_sdiff, mem_univ, true_and]
        constructor
        · intro hi; by_cases h : i ∈ U; exact Or.inr ⟨hi, h⟩; exact Or.inl h
        · rintro (h | ⟨h, _⟩); exact hF_sub (mem_sdiff.mpr ⟨mem_univ _, h⟩); exact h
      have hd : Disjoint F (tc c y ∩ U) := disjoint_left.mpr fun i h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
      have h1 := tc_card hc y
      rw [htc_sp, card_union_of_disjoint hd, hF3] at h1; exact h1.symm
    have hr2 : 2 ≤ rdeg M A y := by
      have hne : x0 ≠ ys := fun e => hx0Y (e ▸ hS3_Y hysS)
      have hsub : ({x0, ys} : B) ⊆ nb E y := by
        intro v hv; rcases (show v = x0 ∨ v = ys by simpa using hv) with rfl | rfl
        · rw [mem_nb, pair_comm]; exact mem_nb.mp hyY
        · exact (mem_inter.mp hys).1
      have := card_le_card hsub; rw [card_pair hne, nb_card hrem2] at this; exact this
    have hdb := d_bound hM y
    have hsp := residual_split hA y
    have htc_pos : 1 ≤ (tc c y ∩ U).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨hutc, huU⟩⟩
    omega
  obtain ⟨T12, hy1_12, hy2_12⟩ := hS3_blk y1 (by simp [S3]) y2 (by simp [S3]) hy21.symm
  obtain ⟨T13, hy1_13, hy3_13⟩ := hS3_blk y1 (by simp [S3]) y3 (by simp [S3]) hy31.symm
  obtain ⟨T23, hy2_23, hy3_23⟩ := hS3_blk y2 (by simp [S3]) y3 (by simp [S3]) hy32.symm
  have hBu1_ex : (cblk c u1).Nonempty := card_pos.mp (by change 0 < csz c u1; have := hpos u1; omega)
  obtain ⟨Bu1, hBu1_mem⟩ := hBu1_ex
  have hBu1c : c Bu1 = u1 := (mem_filter.mp hBu1_mem).2
  have hx0_not_Bu1 : x0 ∉ Bu1.1 := fun hx => by
    have hne : Bu1 ≠ B0 := fun e => hu01.symm (hBu1c.symm.trans ((congrArg c e).trans hB0c))
    exact hc Bu1 B0 hne ⟨x0, mem_inter.mpr ⟨hx, hx0B0⟩⟩ (by
      exfalso; have := hBu1c; exact hu01 (hB0c.symm.trans (by
        have htd1 : (ti (M := M) x0).card = 1 := by
          have := d_bound_quad hM x0; have := residual_split hA x0; rw [ti_card]
          have : 1 ≤ td M x0 := card_pos.mpr ⟨B0.1, mem_filter.mpr ⟨B0.2, hx0B0⟩⟩; omega
        have hEq := Finset.card_le_one.mp htd1.le Bu1 (mem_filter.mpr ⟨mem_attach _ _, hx⟩) B0 (mem_filter.mpr ⟨mem_attach _ _, hx0B0⟩)
        exact congrArg c hEq.symm |>.trans hBu1c)))
  have hw3_not_Bu1 : w3 ∉ Bu1.1 := fun h => disjoint_left.mp ((hA.1 _ hp1A).2 Bu1 hBu1c) h (by simp)
  by_cases htri : y3 ∈ T12.1
  · have hT12_3 : T12.1.card = 3 := by
      have h3 := (mem_filter.mp T12.2).2
      have h4 := QuadFrame.maxSize hL T12.1 (QuadCore.subset hM (mem_filter.mp T12.2).1)
      have hq0 := (hS3_info y1 (by simp [S3])).2.2.2.2
      have hne4 : T12.1.card ≠ 4 := fun h => by
        have : 0 < (M.filter fun b => b.card = 4 ∧ y1 ∈ b).card :=
          card_pos.mpr ⟨T12.1, mem_filter.mpr ⟨(mem_filter.mp T12.2).1, h, hy1_12⟩⟩
        omega
      omega
    have hT12_eq : T12.1 = S3 := (eq_of_subset_of_card_le (by
      intro v hv; rcases (show v = y1 ∨ v = y2 ∨ v = y3 by simpa [S3] using hv) with rfl | rfl | rfl <;> assumption)
      (by rw [hS3_card, hT12_3])).symm
    have hY_no_u1 : ∀ y ∈ Y, u1 ∉ tc c y := by
      intro y hyY
      by_cases hyS : y ∈ S3
      · rw [hS3_tc y hyS]; exact fun h => (mem_sdiff.mp h).2 hu1U
      · refine hnoU_tc y (mem_sdiff.mpr ⟨hyY, hyS⟩) ?_ u1 hu1U
        by_contra hnone
        have hblk : ∀ ys ∈ S3, ∃ T : ↑(Triples M), ys ∈ T.1 ∧ y ∈ T.1 := fun ys hys => by
          have hne : y ≠ ys := fun e => hyS (e ▸ hys)
          refine (hS3_part ys hys y hne).resolve_left fun hE => hnone ⟨ys, mem_inter.mpr ⟨mem_nb.mpr (pair_comm ys y ▸ hE), hys⟩⟩
        choose f hfys hfy using hblk
        have hcol_in : ∀ ys (hys : ys ∈ S3), c (f ys hys) ∈ F.erase (c T12) := fun ys hys => by
          have hFmem : c (f ys hys) ∈ F := hS3_tc ys hys ▸ mem_tc.mpr ⟨f ys hys, hfys ys hys, rfl⟩
          refine mem_erase.mpr ⟨fun hceq => ?_, hFmem⟩
          have hfeq : f ys hys = T12 := by
            by_contra hne; exact hc (f ys hys) T12 hne ⟨ys, mem_inter.mpr ⟨hfys ys hys, hT12_eq ▸ hys⟩⟩ hceq
          exact hyS (hT12_eq ▸ hfeq ▸ hfy ys hys)
        have hinj : Set.InjOn (fun ys : {v // v ∈ S3} => c (f ys.1 ys.2)) (S3.attach : Set {v // v ∈ S3}) := by
          intro a _ b _ hceq
          have hfeq : f a.1 a.2 = f b.1 b.2 := by
            by_contra hne; exact hc (f a.1 a.2) (f b.1 b.2) hne ⟨y, mem_inter.mpr ⟨hfy a.1 a.2, hfy b.1 b.2⟩⟩ hceq
          have hneT : (f a.1 a.2).1 ≠ T12.1 := fun e => hyS (hT12_eq ▸ e ▸ hfy a.1 a.2)
          have hlin := QuadFrame.linear hL (f a.1 a.2).1 (QuadCore.subset hM (mem_filter.mp (f a.1 a.2).2).1)
            T12.1 (QuadCore.subset hM (mem_filter.mp T12.2).1) hneT
          have ha : a.1 ∈ (f a.1 a.2).1 ∩ T12.1 := mem_inter.mpr ⟨hfys a.1 a.2, hT12_eq.symm ▸ a.2⟩
          have hb : b.1 ∈ (f a.1 a.2).1 ∩ T12.1 := mem_inter.mpr ⟨hfeq ▸ hfys b.1 b.2, hT12_eq.symm ▸ b.2⟩
          exact Subtype.ext (Finset.card_le_one.mp hlin a.1 ha b.1 hb)
        have hsub : (S3.attach.image fun ys => c (f ys.1 ys.2)) ⊆ F.erase (c T12) := by
          intro j hj; obtain ⟨ys, _, rfl⟩ := mem_image.mp hj; exact hcol_in ys.1 ys.2
        have hle := card_le_card hsub
        have hcT12F : c T12 ∈ F := hS3_tc y1 (by simp [S3]) ▸ mem_tc.mpr ⟨T12, hy1_12, rfl⟩
        rw [card_image_of_injOn hinj, card_attach, hS3_card, card_erase_of_mem hcT12F, hF3] at hle; omega
    have hBu1_sub : Bu1.1 ⊆ ({w1, w2, w4} : B) := fun v hv => by
      have hvx0 : v ≠ x0 := fun e => hx0_not_Bu1 (e ▸ hv)
      have hvY : v ∉ Y := fun hY => hY_no_u1 v hY (mem_tc.mpr ⟨Bu1, hv, hBu1c⟩)
      have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
      rw [hWeq] at hvW
      rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact (hw3_not_Bu1 hv).elim
      · simp
    have hBu1_eq : Bu1.1 = {w1, w2, w4} := eq_of_subset_of_card_le hBu1_sub (by
      rw [card_insert_of_notMem (by simp [hw12, hw14]), card_pair hw24]
      exact (mem_filter.mp Bu1.2).2)
    have hlin := QuadFrame.linear hL Bu1.1 (QuadCore.subset hM (mem_filter.mp Bu1.2).1)
      B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
      (fun e => hu01.symm (hBu1c.symm.trans ((congrArg c (Subtype.ext e)).trans hB0c)))
    have h12_sub : ({w1, w2} : B) ⊆ Bu1.1 ∩ B0.1 := by
      intro v hv; rcases (show v = w1 ∨ v = w2 by simpa using hv) with rfl | rfl <;>
        exact mem_inter.mpr ⟨by simp [hBu1_eq], by simp [hB0_eq]⟩
    have := (card_le_card h12_sub).trans hlin; rw [card_pair hw12] at this; omega
  · -- Case B: y3 ∉ T12.1
    have hT12_13 : T12 ≠ T13 := fun e => htri (e ▸ hy3_13)
    have hT12_23 : T12 ≠ T23 := fun e => htri (e ▸ hy3_23)
    have hT13_23 : T13 ≠ T23 := fun e => by
      have hy1_23 : y1 ∈ T23.1 := e ▸ hy1_13
      have hlin := QuadFrame.linear hL T12.1 (QuadCore.subset hM (mem_filter.mp T12.2).1)
        T23.1 (QuadCore.subset hM (mem_filter.mp T23.2).1) (fun h => hT12_23 (Subtype.ext h))
      have h12 : ({y1, y2} : B) ⊆ T12.1 ∩ T23.1 := by
        intro v hv; rcases (show v = y1 ∨ v = y2 by simpa using hv) with rfl | rfl <;>
          exact mem_inter.mpr ⟨by assumption, by assumption⟩
      have := (card_le_card h12).trans hlin; rw [card_pair hy21.symm] at this; omega
    let f0 := c T12; let f1 := c T13; let f2 := c T23
    have hf01 : f0 ≠ f1 := hc T12 T13 hT12_13 ⟨y1, mem_inter.mpr ⟨hy1_12, hy1_13⟩⟩
    have hf02 : f0 ≠ f2 := hc T12 T23 hT12_23 ⟨y2, mem_inter.mpr ⟨hy2_12, hy2_23⟩⟩
    have hf12 : f1 ≠ f2 := hc T13 T23 hT13_23 ⟨y3, mem_inter.mpr ⟨hy3_13, hy3_23⟩⟩
    have hf0F : f0 ∈ F := hS3_tc y1 (by simp [S3]) ▸ mem_tc.mpr ⟨T12, hy1_12, rfl⟩
    have hf1F : f1 ∈ F := hS3_tc y1 (by simp [S3]) ▸ mem_tc.mpr ⟨T13, hy1_13, rfl⟩
    have hf2F : f2 ∈ F := hS3_tc y2 (by simp [S3]) ▸ mem_tc.mpr ⟨T23, hy2_23, rfl⟩
    have hFeq : F = {f0, f1, f2} := (eq_of_subset_of_card_le (by
      intro j hj; rcases (show j = f0 ∨ j = f1 ∨ j = f2 by simpa using hj) with rfl | rfl | rfl <;> assumption)
      (by rw [card_insert_of_notMem (by simp [hf01, hf02]), card_pair hf12, hF3])).symm
    obtain ⟨By1, hy1_By1, hBy1_c⟩ := mem_tc.mp (show f2 ∈ tc c y1 by rw [hS3_tc y1 (by simp [S3])]; exact hf2F)
    obtain ⟨By2, hy2_By2, hBy2_c⟩ := mem_tc.mp (show f1 ∈ tc c y2 by rw [hS3_tc y2 (by simp [S3])]; exact hf1F)
    have hBy12_ne : By1 ≠ By2 := fun e => hf12.symm (hBy1_c.symm.trans ((congrArg c e).trans hBy2_c))
    let Q0 := ((univ : B) \ insert x0 S3).filter fun v => ¬ (nb E v ∩ S3).Nonempty
    have hQ0_in_B : ∀ v ∈ Q0, v ∈ By1.1 ∧ v ∈ By2.1 := by
      intro v hv
      obtain ⟨hv_out, hnone⟩ := mem_filter.mp hv
      have hvx0 : v ≠ x0 := fun e => (mem_sdiff.mp hv_out).2 (e ▸ mem_insert_self _ _)
      have hvS : v ∉ S3 := fun h => (mem_sdiff.mp hv_out).2 (mem_insert_of_mem h)
      have hv1 : v ≠ y1 := fun e => hvS (e ▸ by simp [S3])
      have hv2 : v ≠ y2 := fun e => hvS (e ▸ by simp [S3])
      have hv3 : v ≠ y3 := fun e => hvS (e ▸ by simp [S3])
      obtain ⟨B1, hy1_B1, hv_B1⟩ := (hS3_part y1 (by simp [S3]) v hv1).resolve_left
        (fun hE => hnone ⟨y1, mem_inter.mpr ⟨mem_nb.mpr (pair_comm y1 v ▸ hE), by simp [S3]⟩⟩)
      obtain ⟨B2, hy2_B2, hv_B2⟩ := (hS3_part y2 (by simp [S3]) v hv2).resolve_left
        (fun hE => hnone ⟨y2, mem_inter.mpr ⟨mem_nb.mpr (pair_comm y2 v ▸ hE), by simp [S3]⟩⟩)
      obtain ⟨B3, hy3_B3, hv_B3⟩ := (hS3_part y3 (by simp [S3]) v hv3).resolve_left
        (fun hE => hnone ⟨y3, mem_inter.mpr ⟨mem_nb.mpr (pair_comm y3 v ▸ hE), by simp [S3]⟩⟩)
      have hv_not_12 : v ∉ T12.1 := fun hv12 => by
        have hc3F : c B3 ∈ F := hS3_tc y3 (by simp [S3]) ▸ mem_tc.mpr ⟨B3, hy3_B3, rfl⟩
        rw [hFeq] at hc3F
        rcases (show c B3 = f0 ∨ c B3 = f1 ∨ c B3 = f2 by simpa using hc3F) with h0 | h1 | h2
        · have : B3 = T12 := by by_contra hne; exact hc B3 T12 hne ⟨v, mem_inter.mpr ⟨hv_B3, hv12⟩⟩ h0
          exact htri (this ▸ hy3_B3)
        · have hB3eq : B3 = T13 := by by_contra hne; exact hc B3 T13 hne ⟨y3, mem_inter.mpr ⟨hy3_B3, hy3_13⟩⟩ h1
          have hlin := QuadFrame.linear hL T12.1 (QuadCore.subset hM (mem_filter.mp T12.2).1)
            T13.1 (QuadCore.subset hM (mem_filter.mp T13.2).1) (fun h => hT12_13 (Subtype.ext h))
          have hsub : ({v, y1} : B) ⊆ T12.1 ∩ T13.1 := by
            intro a ha; rcases (show a = v ∨ a = y1 by simpa using ha) with rfl | rfl
            · exact mem_inter.mpr ⟨hv12, hB3eq ▸ hv_B3⟩
            · exact mem_inter.mpr ⟨hy1_12, hy1_13⟩
          have := (card_le_card hsub).trans hlin; rw [card_pair hv1] at this; omega
        · have hB3eq : B3 = T23 := by by_contra hne; exact hc B3 T23 hne ⟨y3, mem_inter.mpr ⟨hy3_B3, hy3_23⟩⟩ h2
          have hlin := QuadFrame.linear hL T12.1 (QuadCore.subset hM (mem_filter.mp T12.2).1)
            T23.1 (QuadCore.subset hM (mem_filter.mp T23.2).1) (fun h => hT12_23 (Subtype.ext h))
          have hsub : ({v, y2} : B) ⊆ T12.1 ∩ T23.1 := by
            intro a ha; rcases (show a = v ∨ a = y2 by simpa using ha) with rfl | rfl
            · exact mem_inter.mpr ⟨hv12, hB3eq ▸ hv_B3⟩
            · exact mem_inter.mpr ⟨hy2_12, hy2_23⟩
          have := (card_le_card hsub).trans hlin; rw [card_pair hv2] at this; omega
      have hv_not_13 : v ∉ T13.1 := fun hv13 => by
        have hc2F : c B2 ∈ F := hS3_tc y2 (by simp [S3]) ▸ mem_tc.mpr ⟨B2, hy2_B2, rfl⟩
        rw [hFeq] at hc2F
        rcases (show c B2 = f0 ∨ c B2 = f1 ∨ c B2 = f2 by simpa using hc2F) with h0 | h1 | h2
        · have hB2eq : B2 = T12 := by by_contra hne; exact hc B2 T12 hne ⟨y2, mem_inter.mpr ⟨hy2_B2, hy2_12⟩⟩ h0
          exact hv_not_12 (hB2eq ▸ hv_B2)
        · have hB2eq : B2 = T13 := by by_contra hne; exact hc B2 T13 hne ⟨v, mem_inter.mpr ⟨hv_B2, hv13⟩⟩ h1
          have hlin := QuadFrame.linear hL T12.1 (QuadCore.subset hM (mem_filter.mp T12.2).1)
            T13.1 (QuadCore.subset hM (mem_filter.mp T13.2).1) (fun h => hT12_13 (Subtype.ext h))
          have hsub : ({y1, y2} : B) ⊆ T12.1 ∩ T13.1 := by
            intro a ha; rcases (show a = y1 ∨ a = y2 by simpa using ha) with rfl | rfl
            · exact mem_inter.mpr ⟨hy1_12, hy1_13⟩
            · exact mem_inter.mpr ⟨hy2_12, hB2eq ▸ hy2_B2⟩
          have := (card_le_card hsub).trans hlin; rw [card_pair hy21.symm] at this; omega
        · have hB2eq : B2 = T23 := by by_contra hne; exact hc B2 T23 hne ⟨y2, mem_inter.mpr ⟨hy2_B2, hy2_23⟩⟩ h2
          have hlin := QuadFrame.linear hL T13.1 (QuadCore.subset hM (mem_filter.mp T13.2).1)
            T23.1 (QuadCore.subset hM (mem_filter.mp T23.2).1) (fun h => hT13_23 (Subtype.ext h))
          have hsub : ({v, y3} : B) ⊆ T13.1 ∩ T23.1 := by
            intro a ha; rcases (show a = v ∨ a = y3 by simpa using ha) with rfl | rfl
            · exact mem_inter.mpr ⟨hv13, hB2eq ▸ hv_B2⟩
            · exact mem_inter.mpr ⟨hy3_13, hy3_23⟩
          have := (card_le_card hsub).trans hlin; rw [card_pair hv3] at this; omega
      have hv_not_23 : v ∉ T23.1 := fun hv23 => by
        have hc1F : c B1 ∈ F := hS3_tc y1 (by simp [S3]) ▸ mem_tc.mpr ⟨B1, hy1_B1, rfl⟩
        rw [hFeq] at hc1F
        rcases (show c B1 = f0 ∨ c B1 = f1 ∨ c B1 = f2 by simpa using hc1F) with h0 | h1 | h2
        · have hB1eq : B1 = T12 := by by_contra hne; exact hc B1 T12 hne ⟨y1, mem_inter.mpr ⟨hy1_B1, hy1_12⟩⟩ h0
          exact hv_not_12 (hB1eq ▸ hv_B1)
        · have hB1eq : B1 = T13 := by by_contra hne; exact hc B1 T13 hne ⟨y1, mem_inter.mpr ⟨hy1_B1, hy1_13⟩⟩ h1
          exact hv_not_13 (hB1eq ▸ hv_B1)
        · have hB1eq : B1 = T23 := by by_contra hne; exact hc B1 T23 hne ⟨v, mem_inter.mpr ⟨hv_B1, hv23⟩⟩ h2
          exact hT13_23 (by
            have hlin := QuadFrame.linear hL T12.1 (QuadCore.subset hM (mem_filter.mp T12.2).1)
              T23.1 (QuadCore.subset hM (mem_filter.mp T23.2).1) (fun h => hT12_23 (Subtype.ext h))
            have hsub : ({y1, y2} : B) ⊆ T12.1 ∩ T23.1 := by
              intro a ha; rcases (show a = y1 ∨ a = y2 by simpa using ha) with rfl | rfl
              · exact mem_inter.mpr ⟨hy1_12, hB1eq ▸ hy1_B1⟩
              · exact mem_inter.mpr ⟨hy2_12, hy2_23⟩
            have := (card_le_card hsub).trans hlin; rw [card_pair hy21.symm] at this; omega)
      have hB1_eq : B1 = By1 := by
        have hc1F : c B1 ∈ F := hS3_tc y1 (by simp [S3]) ▸ mem_tc.mpr ⟨B1, hy1_B1, rfl⟩
        rw [hFeq] at hc1F
        rcases (show c B1 = f0 ∨ c B1 = f1 ∨ c B1 = f2 by simpa using hc1F) with h0 | h1 | h2
        · exfalso; have : B1 = T12 := by by_contra hne; exact hc B1 T12 hne ⟨y1, mem_inter.mpr ⟨hy1_B1, hy1_12⟩⟩ h0
          exact hv_not_12 (this ▸ hv_B1)
        · exfalso; have : B1 = T13 := by by_contra hne; exact hc B1 T13 hne ⟨y1, mem_inter.mpr ⟨hy1_B1, hy1_13⟩⟩ h1
          exact hv_not_13 (this ▸ hv_B1)
        · by_contra hne; exact hc B1 By1 hne ⟨y1, mem_inter.mpr ⟨hy1_B1, hy1_By1⟩⟩ (h2.trans hBy1_c.symm)
      have hB2_eq : B2 = By2 := by
        have hc2F : c B2 ∈ F := hS3_tc y2 (by simp [S3]) ▸ mem_tc.mpr ⟨B2, hy2_B2, rfl⟩
        rw [hFeq] at hc2F
        rcases (show c B2 = f0 ∨ c B2 = f1 ∨ c B2 = f2 by simpa using hc2F) with h0 | h1 | h2
        · exfalso; have : B2 = T12 := by by_contra hne; exact hc B2 T12 hne ⟨y2, mem_inter.mpr ⟨hy2_B2, hy2_12⟩⟩ h0
          exact hv_not_12 (this ▸ hv_B2)
        · by_contra hne; exact hc B2 By2 hne ⟨y2, mem_inter.mpr ⟨hy2_B2, hy2_By2⟩⟩ (h1.trans hBy2_c.symm)
        · exfalso; have : B2 = T23 := by by_contra hne; exact hc B2 T23 hne ⟨y2, mem_inter.mpr ⟨hy2_B2, hy2_23⟩⟩ h2
          exact hv_not_23 (this ▸ hv_B2)
      exact ⟨hB1_eq ▸ hv_B1, hB2_eq ▸ hv_B2⟩
    have hQ0_le1 : Q0.card ≤ 1 := by
      have hlin := QuadFrame.linear hL By1.1 (QuadCore.subset hM (mem_filter.mp By1.2).1)
        By2.1 (QuadCore.subset hM (mem_filter.mp By2.2).1) (fun e => hBy12_ne (Subtype.ext e))
      have hsub : Q0 ⊆ By1.1 ∩ By2.1 := fun v hv => mem_inter.mpr (hQ0_in_B v hv)
      exact (card_le_card hsub).trans hlin
    have hBu1_Y_sub : Bu1.1 ∩ Y ⊆ Q0 := fun y hy => by
      obtain ⟨hyB, hyY⟩ := mem_inter.mp hy
      have hyS : y ∉ S3 := fun h => by
        have : u1 ∈ F := hS3_tc y h ▸ mem_tc.mpr ⟨Bu1, hyB, hBu1c⟩
        exact (mem_sdiff.mp this).2 hu1U
      have hyx0 : y ≠ x0 := fun e => hx0Y (e ▸ hyY)
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hyx0, hyS]⟩, fun hne => ?_⟩
      exact hnoU_tc y (mem_sdiff.mpr ⟨hyY, hyS⟩) hne u1 hu1U (mem_tc.mpr ⟨Bu1, hyB, hBu1c⟩)
    have hBu1_W_le2 : (Bu1.1 ∩ W).card ≤ 2 := by
      have hsub : Bu1.1 ∩ W ⊆ insert w4 (Bu1.1 ∩ B0.1) := fun v hv => by
        obtain ⟨hvB, hvW⟩ := mem_inter.mp hv
        rw [hWeq] at hvW
        rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with rfl | rfl | rfl | rfl
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvB, by simp [hB0_eq]⟩)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvB, by simp [hB0_eq]⟩)
        · exact (hw3_not_Bu1 hvB).elim
        · exact mem_insert_self _ _
      have hlin := QuadFrame.linear hL Bu1.1 (QuadCore.subset hM (mem_filter.mp Bu1.2).1)
        B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
        (fun e => hu01.symm (hBu1c.symm.trans ((congrArg c (Subtype.ext e)).trans hB0c)))
      have := (card_le_card hsub).trans (card_insert_le _ _); omega
    have hBu1_sp : Bu1.1 ⊆ (Bu1.1 ∩ Y) ∪ (Bu1.1 ∩ W) := fun v hv => by
      by_cases hvY : v ∈ Y; exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx0 : v ≠ x0 := fun e => hx0_not_Bu1 (e ▸ hv)
        exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩⟩)
    have hBu1_Y_pos : 1 ≤ (Bu1.1 ∩ Y).card := by
      have h3 := (mem_filter.mp Bu1.2).2
      have hle := (card_le_card hBu1_sp).trans (card_union_le _ _)
      omega
    have hQ0_eq1 : Q0.card = 1 := by have := card_le_card hBu1_Y_sub; omega
    obtain ⟨vstar, hQ0_eq⟩ := card_eq_one.mp hQ0_eq1
    have hvstar_Q0 : vstar ∈ Q0 := hQ0_eq ▸ mem_singleton_self vstar
    have hvstar_Bu1 : vstar ∈ Bu1.1 ∧ vstar ∈ Y := by
      obtain ⟨y, hy⟩ := card_pos.mp hBu1_Y_pos
      have hy_eq : y = vstar := mem_singleton.mp (hQ0_eq ▸ hBu1_Y_sub hy)
      exact hy_eq ▸ mem_inter.mp hy
    -- Same for Bu2
    obtain ⟨Bu2, hBu2_mem⟩ := card_pos.mp (show 0 < (cblk c u2).card by change 0 < csz c u2; have := hpos u2; omega)
    have hBu2c : c Bu2 = u2 := (mem_filter.mp hBu2_mem).2
    have hx0_not_Bu2 : x0 ∉ Bu2.1 := fun hx => by
      have htd1 : (ti (M := M) x0).card = 1 := by
        have := d_bound_quad hM x0; have := residual_split hA x0; rw [ti_card]
        have : 1 ≤ td M x0 := card_pos.mpr ⟨B0.1, mem_filter.mpr ⟨B0.2, hx0B0⟩⟩; omega
      have hEq := Finset.card_le_one.mp htd1.le Bu2 (mem_filter.mpr ⟨mem_attach _ _, hx⟩) B0 (mem_filter.mpr ⟨mem_attach _ _, hx0B0⟩)
      exact hu02 (hB0c.symm.trans ((congrArg c hEq.symm).trans hBu2c))
    have hw4_not_Bu2 : w4 ∉ Bu2.1 := fun h => disjoint_left.mp ((hA.1 _ hp2A).2 Bu2 hBu2c) h (by simp)
    have hBu2_Y_sub : Bu2.1 ∩ Y ⊆ Q0 := fun y hy => by
      obtain ⟨hyB, hyY⟩ := mem_inter.mp hy
      have hyS : y ∉ S3 := fun h => by
        have : u2 ∈ F := hS3_tc y h ▸ mem_tc.mpr ⟨Bu2, hyB, hBu2c⟩
        exact (mem_sdiff.mp this).2 hu2U
      have hyx0 : y ≠ x0 := fun e => hx0Y (e ▸ hyY)
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hyx0, hyS]⟩, fun hne => ?_⟩
      exact hnoU_tc y (mem_sdiff.mpr ⟨hyY, hyS⟩) hne u2 hu2U (mem_tc.mpr ⟨Bu2, hyB, hBu2c⟩)
    have hBu2_W_le2 : (Bu2.1 ∩ W).card ≤ 2 := by
      have hsub : Bu2.1 ∩ W ⊆ insert w3 (Bu2.1 ∩ B0.1) := fun v hv => by
        obtain ⟨hvB, hvW⟩ := mem_inter.mp hv
        rw [hWeq] at hvW
        rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with rfl | rfl | rfl | rfl
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvB, by simp [hB0_eq]⟩)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvB, by simp [hB0_eq]⟩)
        · exact mem_insert_self _ _
        · exact (hw4_not_Bu2 hvB).elim
      have hlin := QuadFrame.linear hL Bu2.1 (QuadCore.subset hM (mem_filter.mp Bu2.2).1)
        B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
        (fun e => hu02.symm (hBu2c.symm.trans ((congrArg c (Subtype.ext e)).trans hB0c)))
      have := (card_le_card hsub).trans (card_insert_le _ _); omega
    have hBu2_sp : Bu2.1 ⊆ (Bu2.1 ∩ Y) ∪ (Bu2.1 ∩ W) := fun v hv => by
      by_cases hvY : v ∈ Y; exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx0 : v ≠ x0 := fun e => hx0_not_Bu2 (e ▸ hv)
        exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩⟩)
    have hBu2_Y_pos : 1 ≤ (Bu2.1 ∩ Y).card := by
      have h3 := (mem_filter.mp Bu2.2).2
      have hle := (card_le_card hBu2_sp).trans (card_union_le _ _); omega
    have hvstar_Bu2 : vstar ∈ Bu2.1 := by
      obtain ⟨y, hy⟩ := card_pos.mp hBu2_Y_pos
      have hy_eq : y = vstar := mem_singleton.mp (hQ0_eq ▸ hBu2_Y_sub hy)
      exact hy_eq ▸ (mem_inter.mp hy).1
    -- vstar has td >= 5 (F + u1 + u2) and pd >= 1 ({x0, vstar}), so pd = 1, td = 5, ac = 0, u0 ∉ tc vstar!
    have hvstar_tc : insert u1 (insert u2 F) ⊆ tc c vstar := fun j hj => by
      rcases mem_insert.mp hj with rfl | hj2
      · exact mem_tc.mpr ⟨Bu1, hvstar_Bu1.1, hBu1c⟩
      · rcases mem_insert.mp hj2 with rfl | hjF
        · exact mem_tc.mpr ⟨Bu2, hvstar_Bu2, hBu2c⟩
        · exact mem_cover_iff.mp (hfull j hjF hvstar_Bu1.2)
    have hvstar_td5 : 5 ≤ td M vstar := by
      rw [← tc_card hc vstar]
      have hle := card_le_card hvstar_tc
      have hu1F : u1 ∉ F := fun h => (mem_sdiff.mp h).2 hu1U
      have hu2F : u2 ∉ F := fun h => (mem_sdiff.mp h).2 hu2U
      rw [card_insert_of_notMem (by simp [hu12, hu1F]),
        card_insert_of_notMem hu2F, hF3] at hle; exact hle
    have hvstar_r1 : 1 ≤ rdeg M A vstar := card_pos.mpr ⟨{x0, vstar}, mem_filter.mpr ⟨mem_nb.mp hvstar_Bu1.2, by simp⟩⟩
    have hvstar_pd1 : 1 ≤ pd M vstar := by have := residual_split hA vstar; omega
    have hvstar_db := d_bound hM vstar
    have hvstar_sp := residual_split hA vstar
    have hvstar_ac0 : ac A vstar = 0 := by omega
    have hvstar_td_eq5 : td M vstar = 5 := by omega
    have hvstar_no_u0 : u0 ∉ tc c vstar := fun h => by
      have hsub : insert u0 (insert u1 (insert u2 F)) ⊆ tc c vstar := insert_subset h hvstar_tc
      have hle := card_le_card hsub
      have hu0F : u0 ∉ F := fun h' => (mem_sdiff.mp h').2 hu0U
      have hu1F : u1 ∉ F := fun h' => (mem_sdiff.mp h').2 hu1U
      have hu2F : u2 ∉ F := fun h' => (mem_sdiff.mp h').2 hu2U
      rw [card_insert_of_notMem (by simp [hu01, hu02, hu0F]),
        card_insert_of_notMem (by simp [hu12, hu1F]),
        card_insert_of_notMem hu2F, hF3, tc_card hc vstar] at hle; omega
    -- Parity of u0 on S_cov = (Y \ insert vstar S3) ∪ {w3, w4} (card 5, ODD!)
    let S_cov := (Y \ insert vstar S3) ∪ {w3, w4}
    have hvstar_notS3 : vstar ∉ S3 := fun h => (mem_sdiff.mp (mem_filter.mp hvstar_Q0).1).2 (mem_insert_of_mem h)
    have hdisj_YW : Disjoint (Y \ insert vstar S3) ({w3, w4} : B) := disjoint_left.mpr fun v h1 h2 => by
      rcases (show v = w3 ∨ v = w4 by simpa using h2) with h | h
      · exact hWY w3 hw3W (h ▸ (mem_sdiff.mp h1).1)
      · exact hWY w4 hw4W (h ▸ (mem_sdiff.mp h1).1)
    have hScov_card : S_cov.card = 5 := by
      rw [card_union_of_disjoint hdisj_YW, card_pair hw34,
        card_sdiff_of_subset (insert_subset hvstar_Bu1.2 hS3_Y),
        card_insert_of_notMem hvstar_notS3, hS3_card, hY7]
    -- Every block of cblk c u0 equals B0 (otherwise ⊆ {w3, w4}, card <= 2 < 3)
    have hcu0_only : ∀ B' ∈ cblk c u0, B' = B0 := fun B' hB' => by
      by_contra hne
      have hB'c : c B' = u0 := (mem_filter.mp hB').2
      have hdisjB0 : Disjoint B'.1 B0.1 := disjoint_left.mpr fun v hv1 hv2 =>
        hc B' B0 hne ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ (hB'c.trans hB0c.symm)
      have hsub : B'.1 ⊆ ({w3, w4} : B) := fun v hv => by
        by_cases hvY : v ∈ Y
        · exfalso
          by_cases hvS : v ∈ S3
          · exact (mem_sdiff.mp (hS3_tc v hvS ▸ mem_tc.mpr ⟨B', hv, hB'c⟩)).2 hu0U
          · by_cases hvv : v = vstar
            · exact hvstar_no_u0 (hvv ▸ mem_tc.mpr ⟨B', hv, hB'c⟩)
            · have hv_notQ0 : v ∉ Q0 := fun h => hvv (mem_singleton.mp (hQ0_eq ▸ h))
              have hne_nb : (nb E v ∩ S3).Nonempty := by
                by_contra hno
                have hvx0 : v ≠ x0 := fun e => hx0Y (e ▸ hvY)
                exact hv_notQ0 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvS]⟩, hno⟩)
              exact hnoU_tc v (mem_sdiff.mpr ⟨hvY, hvS⟩) hne_nb u0 hu0U (mem_tc.mpr ⟨B', hv, hB'c⟩)
        · have hvx0 : v ≠ x0 := fun e => disjoint_left.mp hdisjB0 hv (e ▸ hx0B0)
          have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
          rw [hWeq] at hvW
          rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with rfl | rfl | rfl | rfl
          · exact (disjoint_left.mp hdisjB0 hv (by simp [hB0_eq])).elim
          · exact (disjoint_left.mp hdisjB0 hv (by simp [hB0_eq])).elim
          · simp
          · simp
      have hle := card_le_card hsub; rw [card_pair hw34] at hle
      have := (mem_filter.mp B'.2).2; omega
    have hcov_u0 : ∀ v ∈ S_cov, u0 ∈ pc A v := fun v hv => by
      have hv_notB0 : v ∉ B0.1 := fun h => by
        rcases mem_union.mp hv with hY | hW
        · rcases (show v = x0 ∨ v = w1 ∨ v = w2 by simpa [hB0_eq] using h) with hv0 | hv1 | hv2
          · exact hx0Y (hv0 ▸ (mem_sdiff.mp hY).1)
          · exact hWY w1 hw1W (hv1 ▸ (mem_sdiff.mp hY).1)
          · exact hWY w2 hw2W (hv2 ▸ (mem_sdiff.mp hY).1)
        · rcases (show v = w3 ∨ v = w4 by simpa using hW) with hv3 | hv4
          · rw [hv3] at h; rcases (show w3 = x0 ∨ w3 = w1 ∨ w3 = w2 by simpa [hB0_eq] using h) with h1 | h2 | h3
            · exact hWx0 w3 hw3W h1
            · exact hw13 h2.symm
            · exact hw23 h3.symm
          · rw [hv4] at h; rcases (show w4 = x0 ∨ w4 = w1 ∨ w4 = w2 by simpa [hB0_eq] using h) with h1 | h2 | h3
            · exact hWx0 w4 hw4W h1
            · exact hw14 h2.symm
            · exact hw24 h3.symm
      have hnot_tc : u0 ∉ tc c v := fun h => by
        obtain ⟨B', hvB', hB'c⟩ := mem_tc.mp h
        exact hv_notB0 (hcu0_only B' (mem_filter.mpr ⟨mem_attach _ _, hB'c⟩) ▸ hvB')
      have hv_notQ0 : v ∉ Q0 := fun h => by
        have hv_eq : v = vstar := mem_singleton.mp (hQ0_eq ▸ h)
        rcases mem_union.mp hv with hY | hW
        · exact (mem_sdiff.mp hY).2 (hv_eq ▸ mem_insert_self _ _)
        · rcases (show v = w3 ∨ v = w4 by simpa using hW) with hv3 | hv4
          · exact hWY w3 hw3W (hv3 ▸ hv_eq.symm ▸ hvstar_Bu1.2)
          · exact hWY w4 hw4W (hv4 ▸ hv_eq.symm ▸ hvstar_Bu1.2)
      have hvx0 : v ≠ x0 := fun e => hv_notB0 (e ▸ hx0B0)
      have hvS : v ∉ S3 := fun hS => by
        rcases mem_union.mp hv with hY | hW
        · exact (mem_sdiff.mp hY).2 (mem_insert_of_mem hS)
        · rcases (show v = w3 ∨ v = w4 by simpa using hW) with hv3 | hv4
          · exact hWY w3 hw3W (hv3 ▸ hS3_Y hS)
          · exact hWY w4 hw4W (hv4 ▸ hS3_Y hS)
      have hne_nb : (nb E v ∩ S3).Nonempty := by
        by_contra hno
        exact hv_notQ0 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvS]⟩, hno⟩)
      obtain ⟨ys, hys⟩ := hne_nb
      have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hys).1)
      have hu0_used : u0 ∈ used c A v := by
        have : u0 ∈ used c A v ∪ used c A ys := by rw [hun]; exact mem_univ u0
        exact (mem_union.mp this).resolve_right (by rw [(hS3_info ys (mem_inter.mp hys).2).1]; exact fun h => (mem_sdiff.mp h).2 hu0U)
      exact (mem_union.mp hu0_used).resolve_left hnot_tc
    have hclosed : ∀ p ∈ A, p.2 = u0 → (p.1 ∩ S_cov).Nonempty → p.1 ⊆ S_cov := fun p hpA hpu _ v hvp => by
      have hv_notB0 : v ∉ B0.1 := fun h => disjoint_left.mp ((hA.1 p hpA).2 B0 (hB0c.trans hpu.symm)) h hvp
      have hv_notS3 : v ∉ S3 := fun hS => by
        have : 0 < ac A v := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, hvp⟩⟩
        have := (hS3_info v hS).2.2.2.1; omega
      have hv_notvstar : v ≠ vstar := fun e => by
        have : 0 < ac A vstar := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, e ▸ hvp⟩⟩
        omega
      by_cases hvY : v ∈ Y
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hvY, by simp [hv_notvstar, hv_notS3]⟩)
      · have hvx0 : v ≠ x0 := fun e => hv_notB0 (e ▸ hx0B0)
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
        rw [hWeq] at hvW
        rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with rfl | rfl | rfl | rfl
        · exact (hv_notB0 (by simp [hB0_eq])).elim
        · exact (hv_notB0 (by simp [hB0_eq])).elim
        · exact mem_union_right _ (by simp)
        · exact mem_union_right _ (by simp)
    have heven := x0_full_even_pc_cover hA hcov_u0 hclosed
    rw [hScov_card] at heven
    exact (by decide : ¬ Even 5) heven


-- Helper: no big block of M lies inside Y with card 4
private lemma x0_full_no_Y_quad {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} {c : Paint M 6} (hc : Proper c) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hF3 : ((univ : Finset I) \ used c A x0).card = 3)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i)
    (B : ↑(Triples M)) (hBY : B.1 ⊆ nb (remaining M A) x0) : B.1.card = 3 := by
  let F := (univ : Finset I) \ used c A x0
  have hF3' : F.card = 3 := hF3
  have h3 := (mem_filter.mp B.2).2
  have h4 := QuadFrame.maxSize hL B.1 (QuadCore.subset hM (mem_filter.mp B.2).1)
  by_contra hne3
  have hB4 : B.1.card = 4 := by omega
  have hFer : (F.erase (c B)).Nonempty := card_pos.mp (by
    by_cases hcBF : c B ∈ F
    · rw [card_erase_of_mem hcBF, hF3']; omega
    · rw [erase_eq_of_notMem hcBF, hF3']; omega)
  obtain ⟨j, hj_er⟩ := hFer
  have hjF : j ∈ F := (mem_erase.mp hj_er).2
  have hji : j ≠ c B := (mem_erase.mp hj_er).1
  have hex_T : ∀ y ∈ B.1, ∃ T ∈ cblk c j, y ∈ T.1 := fun y hy => by
    obtain ⟨T, hyT, hTj⟩ := mem_tc.mp (mem_cover_iff.mp (hfull j hjF (hBY hy)))
    exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTj⟩, hyT⟩
  choose f hf_mem hfy using hex_T
  have hinj : Set.InjOn (fun y : {v // v ∈ B.1} => f y.1 y.2) (B.1.attach : Set {v // v ∈ B.1}) := by
    intro a _ b _ heq
    dsimp only at heq
    have hneBT : B.1 ≠ (f a.1 a.2).1 := fun e => hji ((mem_filter.mp (hf_mem a.1 a.2)).2.symm.trans (congrArg c (Subtype.ext e)).symm)
    have hlin := QuadFrame.linear hL B.1 (QuadCore.subset hM (mem_filter.mp B.2).1)
      (f a.1 a.2).1 (QuadCore.subset hM (mem_filter.mp (f a.1 a.2).2).1) hneBT
    exact Subtype.ext (Finset.card_le_one.mp hlin a.1 (mem_inter.mpr ⟨a.2, hfy a.1 a.2⟩) b.1 (mem_inter.mpr ⟨b.2, heq ▸ hfy b.1 b.2⟩))
  have hsub : (B.1.attach.image fun y => f y.1 y.2) ⊆ cblk c j := by
    intro T hT; obtain ⟨y, _, rfl⟩ := mem_image.mp hT; exact hf_mem y.1 y.2
  have hle := card_le_card hsub
  rw [card_image_of_injOn hinj, card_attach, hB4] at hle
  have := hcsz3 j; change 4 ≤ csz c j at hle; omega

private lemma x0_full_sum_tcF_ge6 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} {c : Paint M 6} (hc : Proper c) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hrx0 : rdeg M A x0 = 7)
    (hF3 : ((univ : Finset I) \ used c A x0).card = 3)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i) :
    6 ≤ ∑ w ∈ (univ : B) \ insert x0 (nb (remaining M A) x0),
      (tc c w ∩ ((univ : Finset I) \ used c A x0)).card := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let U := used c A x0
  let F := (univ : Finset I) \ U
  have hF3' : F.card = 3 := hF3
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  have hFcsz3 := x0_full_F_csz3 hL hM hc hcsz3 hA hrx0 (by omega) hfull
  have hswap : ∑ w ∈ W, (tc c w ∩ F).card = ∑ j ∈ F, (W ∩ cover c j).card := by
    have h1 : ∀ w ∈ W, (tc c w ∩ F).card = ∑ j ∈ F, if w ∈ cover c j then 1 else 0 := fun w _ => by
      rw [sum_boole, Nat.cast_id]; congr 1; ext j; simp [mem_inter, mem_cover_iff, and_comm]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_boole, Nat.cast_id]; congr 1
  change 6 ≤ ∑ w ∈ W, (tc c w ∩ F).card
  rw [hswap]
  have hper : ∀ j ∈ F, 2 ≤ (W ∩ cover c j).card := fun j hj => by
    have hcov_card : (cover c j).card = ∑ B ∈ cblk c j, B.1.card := by
      have h1 := cover_inter_card_eq_sum hc j univ
      simp only [univ_inter, inter_univ] at h1; exact h1
    have hge9 : 9 ≤ (cover c j).card := by
      rw [hcov_card]
      calc 9 = ∑ _B ∈ cblk c j, 3 := by
            rw [sum_const, smul_eq_mul]; change 9 = csz c j * 3; rw [(hFcsz3 j hj).1]
        _ ≤ ∑ B ∈ cblk c j, B.1.card := sum_le_sum fun B _ => (mem_filter.mp B.2).2
    have hx0_not : x0 ∉ cover c j := fun h => (mem_sdiff.mp hj).2 (mem_union_left _ (mem_cover_iff.mp h))
    have hsub : cover c j ⊆ Y ∪ (W ∩ cover c j) := fun v hv => by
      by_cases hvY : v ∈ Y; exact mem_union_left _ hvY
      · have hvx0 : v ≠ x0 := fun e => hx0_not (e ▸ hv)
        exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩, hv⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _); omega
  calc 6 = ∑ _j ∈ F, 2 := by rw [sum_const, smul_eq_mul, hF3']
    _ ≤ ∑ j ∈ F, (W ∩ cover c j).card := sum_le_sum hper

private lemma x0_full_W_s6_kill_123 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hrx0 : rdeg M A x0 = 7)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i)
    {B0 : ↑(Triples M)} {wa wb wc wd : V} {u0 ua ub : I}
    (hx0B0 : x0 ∈ B0.1) (hB0' : B0.1 = {x0, wa, wb}) (hB0c : c B0 = u0)
    (hW' : (univ : B) \ insert x0 (nb (remaining M A) x0) = {wa, wb, wc, wd})
    (hU' : used c A x0 = {u0, ua, ub})
    (hpcA : (({x0, wc} : B), ua) ∈ A) (hpdA : (({x0, wd} : B), ub) ∈ A)
    (hab : wa ≠ wb) (hac : wa ≠ wc) (had : wa ≠ wd) (hbc : wb ≠ wc) (hbd : wb ≠ wd) (hcd : wc ≠ wd)
    (h0a : u0 ≠ ua) (h0b : u0 ≠ ub) (hab_i : ua ≠ ub)
    (hU3 : (used c A x0).card = 3) (hF3 : ((univ : Finset I) \ used c A x0).card = 3)
    (hW4 : ((univ : B) \ insert x0 (nb (remaining M A) x0)).card = 4)
    (hra : rdeg M A wa = 6) (hrb : rdeg M A wb = 6) (hrc : rdeg M A wc = 6)
    (he_ac : ({wa, wc} : B) ∈ remaining M A) : False := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let U := used c A x0
  let F := (univ : Finset I) \ U
  change W = {wa, wb, wc, wd} at hW'; change U = {u0, ua, ub} at hU'
  change U.card = 3 at hU3; change F.card = 3 at hF3; change W.card = 4 at hW4
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  have hwaW : wa ∈ W := by rw [hW']; simp
  have hwbW : wb ∈ W := by rw [hW']; simp
  have hwcW : wc ∈ W := by rw [hW']; simp
  have hwdW : wd ∈ W := by rw [hW']; simp
  have hu0U' : u0 ∈ U := by rw [hU']; simp
  have huaU' : ua ∈ U := by rw [hU']; simp
  have hubU' : ub ∈ U := by rw [hU']; simp
  have hWx0 : ∀ w ∈ W, w ≠ x0 := fun w hw e => (mem_sdiff.mp hw).2 (e ▸ mem_insert_self _ _)
  have hWY : ∀ w ∈ W, w ∉ Y := fun w hw hY => (mem_sdiff.mp hw).2 (mem_insert_of_mem hY)
  have hwaB0 : wa ∈ B0.1 := by simp [hB0']
  have hwbB0 : wb ∈ B0.1 := by simp [hB0']
  have hab_notE : ({wa, wb} : B) ∉ E := fun hE => lin_disj_pair_triple hL hM hab hwaB0 hwbB0 (mem_sdiff.mp hE).1
  have hnb_card_split : ∀ w ∈ W, rdeg M A w = (nb E w ∩ Y).card + (nb E w ∩ W).card := fun w hw => by
    have hsp : nb E w = (nb E w ∩ Y) ∪ (nb E w ∩ W) := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · intro hv; by_cases hvY : v ∈ Y; exact Or.inl ⟨hv, hvY⟩
        · have hvx0 : v ≠ x0 := fun e => by subst e; have h := mem_nb.mp hv; rw [pair_comm] at h; exact hWY w hw (mem_nb.mpr h)
          exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    change PairDegree E w = _
    rw [← nb_card hrem2 w]
    conv_lhs => rw [hsp]
    rw [card_union_of_disjoint (disjoint_left.mpr fun v h1 h2 => hWY v (mem_inter.mp h2).2 (mem_inter.mp h1).2)]
  have hnbW_le3 : ∀ w ∈ W, (nb E w ∩ W).card ≤ 3 := fun w hw => by
    have hsub : nb E w ∩ W ⊆ W.erase w := fun v hv =>
      mem_erase.mpr ⟨fun e => not_self_nb w (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ (mem_inter.mp hv).1))).1), (mem_inter.mp hv).2⟩
    have := card_le_card hsub; rw [card_erase_of_mem hw, hW4] at this; exact this
  have hnb_wa_W : (nb E wa ∩ W).card ≤ 2 := by
    have hsub : nb E wa ∩ W ⊆ ({wc, wd} : B) := fun v hv => by
      obtain ⟨hve, hvW⟩ := mem_inter.mp hv; rw [hW'] at hvW
      rcases (show v = wa ∨ v = wb ∨ v = wc ∨ v = wd by simpa using hvW) with h | h | h | h
      · exact (not_self_nb wa (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (h ▸ hve))).1)).elim
      · exact (hab_notE (h ▸ mem_nb.mp hve)).elim
      · simp [h]
      · simp [h]
    exact (card_le_card hsub).trans (by rw [card_pair hcd])
  have hnb_wb_W : (nb E wb ∩ W).card ≤ 2 := by
    have hsub : nb E wb ∩ W ⊆ ({wc, wd} : B) := fun v hv => by
      obtain ⟨hve, hvW⟩ := mem_inter.mp hv; rw [hW'] at hvW
      rcases (show v = wa ∨ v = wb ∨ v = wc ∨ v = wd by simpa using hvW) with h | h | h | h
      · exact (hab_notE (pair_comm wb wa ▸ h ▸ mem_nb.mp hve)).elim
      · exact (not_self_nb wb (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (h ▸ hve))).1)).elim
      · simp [h]
      · simp [h]
    exact (card_le_card hsub).trans (by rw [card_pair hcd])
  have hdisj_ac : Disjoint (nb E wa ∩ Y) (nb E wc ∩ Y) :=
    x0_full_disj_nbY_of_s6W_edge hM huniq hc hA hmin hF3 hfull hwaW hwcW hra hrc he_ac
  have h4a : 4 ≤ (nb E wa ∩ Y).card := by have := hnb_card_split wa hwaW; omega
  have h4b : 4 ≤ (nb E wb ∩ Y).card := by have := hnb_card_split wb hwbW; omega
  have h3c : 3 ≤ (nb E wc ∩ Y).card := by have := hnb_card_split wc hwcW; have := hnbW_le3 wc hwcW; omega
  have hle7 := card_le_card (union_subset (inter_subset_right (s₁ := nb E wa) (s₂ := Y)) (inter_subset_right (s₁ := nb E wc) (s₂ := Y)))
  rw [card_union_of_disjoint hdisj_ac, hY7] at hle7
  have hYa4 : (nb E wa ∩ Y).card = 4 := by omega
  have hYc3 : (nb E wc ∩ Y).card = 3 := by omega
  have hWc3 : (nb E wc ∩ W).card = 3 := by have := hnb_card_split wc hwcW; omega
  have hWa2 : (nb E wa ∩ W).card = 2 := by have := hnb_card_split wa hwaW; omega
  have hWc_eq : nb E wc ∩ W = W.erase wc := eq_of_subset_of_card_le
    (fun v hv => mem_erase.mpr ⟨fun e => not_self_nb wc (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ (mem_inter.mp hv).1))).1), (mem_inter.mp hv).2⟩)
    (by rw [card_erase_of_mem hwcW, hW4, hWc3])
  have he_bc : ({wb, wc} : B) ∈ E := by
    have : wb ∈ nb E wc ∩ W := hWc_eq ▸ mem_erase.mpr ⟨hbc, hwbW⟩
    rw [pair_comm]; exact mem_nb.mp (mem_inter.mp this).1
  have he_cd : ({wc, wd} : B) ∈ E := by
    have : wd ∈ nb E wc ∩ W := hWc_eq ▸ mem_erase.mpr ⟨hcd.symm, hwdW⟩
    exact mem_nb.mp (mem_inter.mp this).1
  have hdisj_bc : Disjoint (nb E wb ∩ Y) (nb E wc ∩ Y) :=
    x0_full_disj_nbY_of_s6W_edge hM huniq hc hA hmin hF3 hfull hwbW hwcW hrb hrc he_bc
  have hle7b := card_le_card (union_subset (inter_subset_right (s₁ := nb E wb) (s₂ := Y)) (inter_subset_right (s₁ := nb E wc) (s₂ := Y)))
  rw [card_union_of_disjoint hdisj_bc, hY7] at hle7b
  have hYb4 : (nb E wb ∩ Y).card = 4 := by omega
  have hWb2 : (nb E wb ∩ W).card = 2 := by have := hnb_card_split wb hwbW; omega
  have hWa_eq : nb E wa ∩ W = {wc, wd} := eq_of_subset_of_card_le (fun v hv => by
    obtain ⟨hve, hvW⟩ := mem_inter.mp hv; rw [hW'] at hvW
    rcases (show v = wa ∨ v = wb ∨ v = wc ∨ v = wd by simpa using hvW) with h | h | h | h
    · exact (not_self_nb wa (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (h ▸ hve))).1)).elim
    · exact (hab_notE (h ▸ mem_nb.mp hve)).elim
    · simp [h]
    · simp [h]) (by rw [card_pair hcd, hWa2])
  have hWb_eq : nb E wb ∩ W = {wc, wd} := eq_of_subset_of_card_le (fun v hv => by
    obtain ⟨hve, hvW⟩ := mem_inter.mp hv; rw [hW'] at hvW
    rcases (show v = wa ∨ v = wb ∨ v = wc ∨ v = wd by simpa using hvW) with h | h | h | h
    · exact (hab_notE (pair_comm wb wa ▸ h ▸ mem_nb.mp hve)).elim
    · exact (not_self_nb wb (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (h ▸ hve))).1)).elim
    · simp [h]
    · simp [h]) (by rw [card_pair hcd, hWb2])
  have he_ad : ({wa, wd} : B) ∈ E := mem_nb.mp (mem_inter.mp (show wd ∈ nb E wa ∩ W by rw [hWa_eq]; simp)).1
  have he_bd : ({wb, wd} : B) ∈ E := mem_nb.mp (mem_inter.mp (show wd ∈ nb E wb ∩ W by rw [hWb_eq]; simp)).1
  let Y4 := nb E wa ∩ Y
  let Y3 := nb E wc ∩ Y
  have hY_part : Y = Y4 ∪ Y3 := (eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    (by rw [card_union_of_disjoint hdisj_ac, hYa4, hYc3, hY7])).symm
  have hYb_eq : nb E wb ∩ Y = Y4 := by
    have hsub : nb E wb ∩ Y ⊆ Y4 := fun y hy => by
      rcases mem_union.mp (hY_part ▸ (mem_inter.mp hy).2) with h4 | h3
      · exact h4
      · exact (disjoint_left.mp hdisj_bc hy h3).elim
    exact eq_of_subset_of_card_le hsub (by rw [hYa4, hYb4])
  have hUa3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wa (hWx0 wa hwaW) hra).2
  have hUb3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wb (hWx0 wb hwbW) hrb).2
  have hUc3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wc (hWx0 wc hwcW) hrc).2
  have hun_ac := no_add hA hmin he_ac
  have hun_bc := no_add hA hmin he_bc
  have hdisj_uac : Disjoint (used c A wa) (used c A wc) := by
    have h := card_union_add_card_inter (used c A wa) (used c A wc)
    rw [hun_ac, card_univ, Fintype.card_fin] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hdisj_ubc : Disjoint (used c A wb) (used c A wc) := by
    have h := card_union_add_card_inter (used c A wb) (used c A wc)
    rw [hun_bc, card_univ, Fintype.card_fin] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hUab_eq : used c A wa = used c A wb := by
    ext i; constructor <;> intro hi
    · exact (mem_union.mp (hun_bc ▸ mem_univ i)).resolve_right (disjoint_left.mp hdisj_uac hi)
    · exact (mem_union.mp (hun_ac ▸ mem_univ i)).resolve_right (disjoint_left.mp hdisj_ubc hi)
  have hUd_univ : used c A wd = univ := eq_univ_of_forall fun i => by
    by_cases hia : i ∈ used c A wa
    · exact (mem_union.mp (no_add hA hmin he_cd ▸ mem_univ i)).resolve_left (disjoint_left.mp hdisj_uac hia)
    · exact (mem_union.mp (no_add hA hmin he_ad ▸ mem_univ i)).resolve_left hia
  have htd_wd_le2 : td M wd ≤ 2 := by
    have huc := used_card hc hA wd; rw [hUd_univ, card_univ, Fintype.card_fin] at huc
    have hr3 : 3 ≤ rdeg M A wd := by
      have hsub : ({wa, wb, wc} : B) ⊆ nb E wd := fun v hv => by
        rcases (show v = wa ∨ v = wb ∨ v = wc by simpa using hv) with h | h | h
        · rw [h, mem_nb, pair_comm]; exact he_ad
        · rw [h, mem_nb, pair_comm]; exact he_bd
        · rw [h, mem_nb, pair_comm]; exact he_cd
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, nb_card hrem2] at hle; exact hle
    have hdb := d_bound hM wd; have hsp := residual_split hA wd; omega
  have hu0_wa : u0 ∈ used c A wa := mem_union_left _ (mem_tc.mpr ⟨B0, hwaB0, hB0c⟩)
  have hua_wc : ua ∈ used c A wc := mem_union_right _ (mem_pc.mpr ⟨({x0, wc}, ua), hpcA, by simp, rfl⟩)
  have hua_not_wa : ua ∉ used c A wa := disjoint_right.mp hdisj_uac hua_wc
  have hu0_not_wc : u0 ∉ used c A wc := disjoint_left.mp hdisj_uac hu0_wa
  obtain ⟨Bua, hBua_mem⟩ := card_pos.mp (show 0 < (cblk c ua).card by change 0 < csz c ua; have := hpos ua; omega)
  have hBuac : c Bua = ua := (mem_filter.mp hBua_mem).2
  obtain ⟨Bub, hBub_mem⟩ := card_pos.mp (show 0 < (cblk c ub).card by change 0 < csz c ub; have := hpos ub; omega)
  have hBubc : c Bub = ub := (mem_filter.mp hBub_mem).2
  have htd_x0_1 : (ti (M := M) x0).card = 1 := by
    have := d_bound_quad hM x0; have := residual_split hA x0; rw [ti_card]
    have : 1 ≤ td M x0 := card_pos.mpr ⟨B0.1, mem_filter.mpr ⟨B0.2, hx0B0⟩⟩; omega
  have hx0_not_Bua : x0 ∉ Bua.1 := fun hx =>
    h0a (hB0c.symm.trans ((congrArg c (Finset.card_le_one.mp htd_x0_1.le B0 (mem_filter.mpr ⟨mem_attach _ _, hx0B0⟩) Bua (mem_filter.mpr ⟨mem_attach _ _, hx⟩))).trans hBuac))
  have hx0_not_Bub : x0 ∉ Bub.1 := fun hx =>
    h0b (hB0c.symm.trans ((congrArg c (Finset.card_le_one.mp htd_x0_1.le B0 (mem_filter.mpr ⟨mem_attach _ _, hx0B0⟩) Bub (mem_filter.mpr ⟨mem_attach _ _, hx⟩))).trans hBubc))
  have hwc_not_Bua : wc ∉ Bua.1 := fun h => disjoint_left.mp ((hA.1 _ hpcA).2 Bua hBuac) h (by simp)
  have hwd_not_Bub : wd ∉ Bub.1 := fun h => disjoint_left.mp ((hA.1 _ hpdA).2 Bub hBubc) h (by simp)
  have hwa_not_Bua : wa ∉ Bua.1 := fun h => hua_not_wa (mem_union_left _ (mem_tc.mpr ⟨Bua, h, hBuac⟩))
  have hwb_not_Bua : wb ∉ Bua.1 := fun h => hua_not_wa (hUab_eq ▸ mem_union_left _ (mem_tc.mpr ⟨Bua, h, hBuac⟩))
  by_cases hub_wa : ub ∈ used c A wa
  · have hub_not_wc : ub ∉ used c A wc := disjoint_left.mp hdisj_uac hub_wa
    have hsum_tcF : 6 ≤ ∑ w ∈ W, (tc c w ∩ F).card := x0_full_sum_tcF_ge6 hL hM hc hcsz3 hA hrx0 hF3 hfull
    have hcard_wa_F : (tc c wa ∩ F).card ≤ 1 := by
      have hsub : insert u0 (insert ub (tc c wa ∩ F)) ⊆ used c A wa := fun j hj => by
        rcases mem_insert.mp hj with rfl | hj2; exact hu0_wa
        · rcases mem_insert.mp hj2 with rfl | hj3; exact hub_wa; exact mem_union_left _ (mem_inter.mp hj3).1
      have hle := card_le_card hsub
      have h0n : u0 ∉ tc c wa ∩ F := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hu0U'
      have hbn : ub ∉ tc c wa ∩ F := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hubU'
      rw [card_insert_of_notMem (by simp [h0b, h0n]), card_insert_of_notMem hbn] at hle; omega
    have hcard_wb_F : (tc c wb ∩ F).card ≤ 1 := by
      have hsub : insert u0 (insert ub (tc c wb ∩ F)) ⊆ used c A wb := fun j hj => by
        rcases mem_insert.mp hj with rfl | hj2; exact hUab_eq ▸ hu0_wa
        · rcases mem_insert.mp hj2 with rfl | hj3; exact hUab_eq ▸ hub_wa; exact mem_union_left _ (mem_inter.mp hj3).1
      have hle := card_le_card hsub
      have h0n : u0 ∉ tc c wb ∩ F := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hu0U'
      have hbn : ub ∉ tc c wb ∩ F := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hubU'
      rw [card_insert_of_notMem (by simp [h0b, h0n]), card_insert_of_notMem hbn] at hle; omega
    have hcard_wc_F : (tc c wc ∩ F).card ≤ 2 := by
      have hsub : insert ua (tc c wc ∩ F) ⊆ used c A wc := fun j hj => by
        rcases mem_insert.mp hj with rfl | hj2; exact hua_wc; exact mem_union_left _ (mem_inter.mp hj2).1
      have hle := card_le_card hsub
      have han : ua ∉ tc c wc ∩ F := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 huaU'
      rw [card_insert_of_notMem han] at hle; omega
    have hcard_wd_F : (tc c wd ∩ F).card ≤ td M wd := by
      rw [← tc_card hc wd]; exact card_le_card inter_subset_left
    have hsum_eq : ∑ w ∈ W, (tc c w ∩ F).card =
        (tc c wa ∩ F).card + (tc c wb ∩ F).card + (tc c wc ∩ F).card + (tc c wd ∩ F).card := by
      rw [hW', sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_pair hcd]; omega
    have htc_wd_eq : (tc c wd ∩ F).card = 2 := by omega
    have htc_wa_F1 : (tc c wa ∩ F).card = 1 := by omega
    have htc_wb_F1 : (tc c wb ∩ F).card = 1 := by omega
    have htd_wd2 : td M wd = 2 := by omega
    have hwd_tc_sub_F : tc c wd ⊆ F := by
      have heq : tc c wd ∩ F = tc c wd := eq_of_subset_of_card_le inter_subset_left (by rw [tc_card hc wd, htd_wd2, htc_wd_eq])
      exact heq ▸ inter_subset_right
    have hwd_not_Bua : wd ∉ Bua.1 := fun h => (mem_sdiff.mp (hwd_tc_sub_F (mem_tc.mpr ⟨Bua, h, hBuac⟩))).2 huaU'
    have hY3_no_ua : ∀ y ∈ Y3, ua ∉ tc c y := fun y hy hua_y => by
      have hyY := (mem_inter.mp hy).2; have hey := mem_nb.mp (mem_inter.mp hy).1
      have hu0y : u0 ∈ used c A y := (mem_union.mp (no_add hA hmin hey ▸ mem_univ u0)).resolve_left hu0_not_wc
      have huby : ub ∈ used c A y := (mem_union.mp (no_add hA hmin hey ▸ mem_univ ub)).resolve_left hub_not_wc
      have huay : ua ∈ used c A y := mem_union_left _ hua_y
      have hUsub : U ⊆ used c A y := fun u hu => by rw [hU'] at hu; rcases (show u = u0 ∨ u = ua ∨ u = ub by simpa using hu) with rfl | rfl | rfl <;> assumption
      have husedU3 : (used c A y ∩ U).card = 3 := by rw [inter_eq_right.mpr hUsub]; exact hU3
      have htcU1 : 1 ≤ (tc c y ∩ U).card := card_pos.mpr ⟨ua, mem_inter.mpr ⟨hua_y, huaU'⟩⟩
      have hnbW1 : 1 ≤ (nb E y ∩ W).card := card_pos.mpr ⟨wc, mem_inter.mpr ⟨mem_nb.mpr (pair_comm wc y ▸ hey), hwcW⟩⟩
      have hbd : (nb E y ∩ W).card + (used c A y ∩ U).card + (tc c y ∩ U).card ≤ 4 :=
        x0_full_Y_deg_U_bound hM hc hA hF3 hfull y hyY
      omega
    have hBua_sub_Y4 : Bua.1 ⊆ Y4 := fun v hv => by
      by_cases hvY : v ∈ Y
      · rcases mem_union.mp (hY_part ▸ hvY) with h4 | h3; exact h4; exact (hY3_no_ua v h3 (mem_tc.mpr ⟨Bua, hv, hBuac⟩)).elim
      · exfalso
        have hvx0 : v ≠ x0 := fun e => hx0_not_Bua (e ▸ hv)
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
        rw [hW'] at hvW
        rcases (show v = wa ∨ v = wb ∨ v = wc ∨ v = wd by simpa using hvW) with h | h | h | h
        · exact hwa_not_Bua (h ▸ hv)
        · exact hwb_not_Bua (h ▸ hv)
        · exact hwc_not_Bua (h ▸ hv)
        · exact hwd_not_Bua (h ▸ hv)
    have hBua_3 : Bua.1.card = 3 := x0_full_no_Y_quad hL hM hc hcsz3 hF3 hfull Bua (hBua_sub_Y4.trans inter_subset_right)
    have hBua_no_ub : ∀ y ∈ Bua.1, ub ∉ used c A y := fun y hy hub_y => by
      have hy4 := hBua_sub_Y4 hy; have hyY := (mem_inter.mp hy4).2
      have hnbW2 : 2 ≤ (nb E y ∩ W).card := by
        have hsub : ({wa, wb} : B) ⊆ nb E y ∩ W := fun v hv => by
          rcases (show v = wa ∨ v = wb by simpa using hv) with h | h
          · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm wa y ▸ mem_nb.mp (mem_inter.mp hy4).1), hwaW⟩
          · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm wb y ▸ mem_nb.mp (mem_inter.mp (hYb_eq.symm ▸ hy4)).1), hwbW⟩
        have := card_le_card hsub; rw [card_pair hab] at this; exact this
      have hua_tc : ua ∈ tc c y := mem_tc.mpr ⟨Bua, hy, hBuac⟩
      have htcU1 : 1 ≤ (tc c y ∩ U).card := card_pos.mpr ⟨ua, mem_inter.mpr ⟨hua_tc, huaU'⟩⟩
      have husedU2 : 2 ≤ (used c A y ∩ U).card := by
        have hsub : ({ua, ub} : Finset I) ⊆ used c A y ∩ U := fun j hj => by
          rcases (show j = ua ∨ j = ub by simpa using hj) with h | h
          · rw [h]; exact mem_inter.mpr ⟨mem_union_left _ hua_tc, huaU'⟩
          · rw [h]; exact mem_inter.mpr ⟨hub_y, hubU'⟩
        have := card_le_card hsub; rw [card_pair hab_i] at this; exact this
      have hbd : (nb E y ∩ W).card + (used c A y ∩ U).card + (tc c y ∩ U).card ≤ 4 :=
        x0_full_Y_deg_U_bound hM hc hA hF3 hfull y hyY
      omega
    have hwa_no_ub_tc : ub ∉ tc c wa := fun h => by
      have htd2 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wa (hWx0 wa hwaW) hra).1
      have hsub : insert u0 (insert ub (tc c wa ∩ F)) ⊆ tc c wa := fun j hj => by
        rcases mem_insert.mp hj with rfl | hj2; exact mem_tc.mpr ⟨B0, hwaB0, hB0c⟩
        · rcases mem_insert.mp hj2 with rfl | hj3; exact h; exact (mem_inter.mp hj3).1
      have hle := card_le_card hsub
      have h0n : u0 ∉ tc c wa ∩ F := fun h' => (mem_sdiff.mp (mem_inter.mp h').2).2 hu0U'
      have hbn : ub ∉ tc c wa ∩ F := fun h' => (mem_sdiff.mp (mem_inter.mp h').2).2 hubU'
      rw [card_insert_of_notMem (by simp [h0b, h0n]), card_insert_of_notMem hbn, htc_wa_F1, tc_card hc wa] at hle; omega
    have hwb_no_ub_tc : ub ∉ tc c wb := fun h => by
      have htd2 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wb (hWx0 wb hwbW) hrb).1
      have hsub : insert u0 (insert ub (tc c wb ∩ F)) ⊆ tc c wb := fun j hj => by
        rcases mem_insert.mp hj with rfl | hj2; exact mem_tc.mpr ⟨B0, hwbB0, hB0c⟩
        · rcases mem_insert.mp hj2 with rfl | hj3; exact h; exact (mem_inter.mp hj3).1
      have hle := card_le_card hsub
      have h0n : u0 ∉ tc c wb ∩ F := fun h' => (mem_sdiff.mp (mem_inter.mp h').2).2 hu0U'
      have hbn : ub ∉ tc c wb ∩ F := fun h' => (mem_sdiff.mp (mem_inter.mp h').2).2 hubU'
      rw [card_insert_of_notMem (by simp [h0b, h0n]), card_insert_of_notMem hbn, htc_wb_F1, tc_card hc wb] at hle; omega
    have hBub_sub : Bub.1 ⊆ Y \ Bua.1 := fun v hv => by
      by_cases hvY : v ∈ Y
      · exact mem_sdiff.mpr ⟨hvY, fun hvA => hBua_no_ub v hvA (mem_union_left _ (mem_tc.mpr ⟨Bub, hv, hBubc⟩))⟩
      · exfalso
        have hvx0 : v ≠ x0 := fun e => hx0_not_Bub (e ▸ hv)
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
        rw [hW'] at hvW
        rcases (show v = wa ∨ v = wb ∨ v = wc ∨ v = wd by simpa using hvW) with h | h | h | h
        · exact hwa_no_ub_tc (mem_tc.mpr ⟨Bub, h ▸ hv, hBubc⟩)
        · exact hwb_no_ub_tc (mem_tc.mpr ⟨Bub, h ▸ hv, hBubc⟩)
        · exact hub_not_wc (mem_union_left _ (mem_tc.mpr ⟨Bub, h ▸ hv, hBubc⟩))
        · exact hwd_not_Bub (h ▸ hv)
    have hBub_3 : Bub.1.card = 3 := x0_full_no_Y_quad hL hM hc hcsz3 hF3 hfull Bub (hBub_sub.trans sdiff_subset)
    have hub_pc_wa : ub ∈ pc A wa := (mem_union.mp hub_wa).resolve_left hwa_no_ub_tc
    have hub_pc_wb : ub ∈ pc A wb := (mem_union.mp (show ub ∈ used c A wb from hUab_eq ▸ hub_wa)).resolve_left hwb_no_ub_tc
    obtain ⟨pa, hpaA, hwa_pa, hpa_c⟩ := mem_pc.mp hub_pc_wa
    obtain ⟨pb, hpbA, hwb_pb, hpb_c⟩ := mem_pc.mp hub_pc_wb
    obtain ⟨va, hva_wa, hpa_eq⟩ := ends (pair2 (hA.1 pa hpaA).1) hwa_pa
    obtain ⟨vb, hvb_wb, hpb_eq⟩ := ends (pair2 (hA.1 pb hpbA).1) hwb_pb
    have hpa_ne_pb : pa ≠ pb := fun e => by
      have hwb_pa : wb ∈ pa.1 := e ▸ hwb_pb
      have hpa_ab : pa.1 = {wa, wb} := (eq_of_subset_of_card_le (by
        intro v hv; rcases (show v = wa ∨ v = wb by simpa using hv) with h | h; rw [h]; exact hwa_pa; rw [h]; exact hwb_pa)
        (by rw [card_pair hab, pair2 (hA.1 pa hpaA).1])).symm
      exact lin_disj_pair_triple hL hM hab hwaB0 hwbB0 (hpa_ab ▸ (hA.1 pa hpaA).1)
    have hvab_ne : va ≠ vb := fun e =>
      disjoint_left.mp ((hA.2 pa hpaA pb hpbA hpa_ne_pb).2 (hpa_c.trans hpb_c.symm))
        (show va ∈ pa.1 by simp [hpa_eq]) (show va ∈ pb.1 by simp [hpb_eq, e])
    have hpartner_in : ∀ (p : Entry) (w v : V), p ∈ A → p.2 = ub → p.1 = {w, v} → v ≠ w →
        w ∈ ({wa, wb} : B) → v ∈ (Y \ Bua.1) \ Bub.1 := by
      intro p w v hpA hpc hpeq hvw hw_ab
      have hv_notBub : v ∉ Bub.1 := fun h => disjoint_left.mp ((hA.1 p hpA).2 Bub (hBubc.trans hpc.symm)) h (by simp [hpeq])
      have hp_ne_d : p ≠ ({x0, wd}, ub) := fun eq => by
        have h1 : p.1 = {x0, wd} := congrArg Prod.fst eq
        have : w ∈ ({x0, wd} : B) := h1 ▸ (show w ∈ p.1 by simp [hpeq])
        rcases (show w = x0 ∨ w = wd by simpa using this) with h1 | h2
        · rcases (show w = wa ∨ w = wb by simpa using hw_ab) with h | h
          · exact hWx0 wa hwaW (h ▸ h1)
          · exact hWx0 wb hwbW (h ▸ h1)
        · rcases (show w = wa ∨ w = wb by simpa using hw_ab) with h | h
          · exact had (h ▸ h2)
          · exact hbd (h ▸ h2)
      have hv_notx0 : v ≠ x0 := fun e => disjoint_left.mp ((hA.2 p hpA ({x0, wd}, ub) hpdA hp_ne_d).2 hpc) (show v ∈ p.1 by simp [hpeq]) (by simp [e])
      have hv_notwd : v ≠ wd := fun e => disjoint_left.mp ((hA.2 p hpA ({x0, wd}, ub) hpdA hp_ne_d).2 hpc) (show v ∈ p.1 by simp [hpeq]) (by simp [e])
      have hv_notwc : v ≠ wc := fun e => hub_not_wc (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ by simp [hpeq], hpc⟩))
      have hv_notwa : v ≠ wa := fun e => by
        rcases (show w = wa ∨ w = wb by simpa using hw_ab) with h | h
        · exact hvw (e.trans h.symm)
        · exact lin_disj_pair_triple hL hM hab hwaB0 hwbB0 (by rw [pair_comm, ← e, ← h, ← hpeq]; exact (hA.1 p hpA).1)
      have hv_notwb : v ≠ wb := fun e => by
        rcases (show w = wa ∨ w = wb by simpa using hw_ab) with h | h
        · exact lin_disj_pair_triple hL hM hab hwaB0 hwbB0 (by rw [← e, ← h, ← hpeq]; exact (hA.1 p hpA).1)
        · exact hvw (e.trans h.symm)
      have hvY : v ∈ Y := by
        by_contra hvY
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hv_notx0, hvY]⟩
        rw [hW'] at hvW
        rcases (show v = wa ∨ v = wb ∨ v = wc ∨ v = wd by simpa using hvW) with h | h | h | h
        · exact hv_notwa h
        · exact hv_notwb h
        · exact hv_notwc h
        · exact hv_notwd h
      have hv_notBua : v ∉ Bua.1 := fun h => hBua_no_ub v h (mem_union_right _ (mem_pc.mpr ⟨p, hpA, by simp [hpeq], hpc⟩))
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvY, hv_notBua⟩, hv_notBub⟩
    have hva_in := hpartner_in pa wa va hpaA hpa_c hpa_eq hva_wa (by simp)
    have hvb_in := hpartner_in pb wb vb hpbA hpb_c hpb_eq hvb_wb (by simp)
    have hsub2 : ({va, vb} : B) ⊆ (Y \ Bua.1) \ Bub.1 := fun v hv => by
      rcases (show v = va ∨ v = vb by simpa using hv) with h | h; exact h ▸ hva_in; exact h ▸ hvb_in
    have hle := card_le_card hsub2
    rw [card_pair hvab_ne, card_sdiff_of_subset hBub_sub, card_sdiff_of_subset (hBua_sub_Y4.trans inter_subset_right),
      hY7, hBua_3, hBub_3] at hle; omega
  · have hY4_tdU0 : ∀ y ∈ Y4, (tc c y ∩ U).card = 0 := fun y hy => by
      have hyY := (mem_inter.mp hy).2; have hea := mem_nb.mp (mem_inter.mp hy).1
      have huay : ua ∈ used c A y := (mem_union.mp (no_add hA hmin hea ▸ mem_univ ua)).resolve_left hua_not_wa
      have huby : ub ∈ used c A y := (mem_union.mp (no_add hA hmin hea ▸ mem_univ ub)).resolve_left hub_wa
      have husedU2 : 2 ≤ (used c A y ∩ U).card := by
        have hsub : ({ua, ub} : Finset I) ⊆ used c A y ∩ U := fun j hj => by
          rcases (show j = ua ∨ j = ub by simpa using hj) with h | h
          · rw [h]; exact mem_inter.mpr ⟨huay, huaU'⟩
          · rw [h]; exact mem_inter.mpr ⟨huby, hubU'⟩
        have := card_le_card hsub; rw [card_pair hab_i] at this; exact this
      have hnbW2 : 2 ≤ (nb E y ∩ W).card := by
        have hsub : ({wa, wb} : B) ⊆ nb E y ∩ W := fun v hv => by
          rcases (show v = wa ∨ v = wb by simpa using hv) with h | h
          · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm wa y ▸ hea), hwaW⟩
          · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm wb y ▸ mem_nb.mp (mem_inter.mp (hYb_eq.symm ▸ hy)).1), hwbW⟩
        have := card_le_card hsub; rw [card_pair hab] at this; exact this
      have hbd : (nb E y ∩ W).card + (used c A y ∩ U).card + (tc c y ∩ U).card ≤ 4 :=
        x0_full_Y_deg_U_bound hM hc hA hF3 hfull y hyY
      omega
    have hwa_not_Bub : wa ∉ Bub.1 := fun h => hub_wa (mem_union_left _ (mem_tc.mpr ⟨Bub, h, hBubc⟩))
    have hwb_not_Bub : wb ∉ Bub.1 := fun h => hub_wa (hUab_eq ▸ mem_union_left _ (mem_tc.mpr ⟨Bub, h, hBubc⟩))
    have hBua_sub : Bua.1 ⊆ insert wd Y3 := fun v hv => by
      by_cases hvY : v ∈ Y
      · rcases mem_union.mp (hY_part ▸ hvY) with h4 | h3
        · exfalso; have h0 := hY4_tdU0 v h4
          have : 0 < (tc c v ∩ U).card := card_pos.mpr ⟨ua, mem_inter.mpr ⟨mem_tc.mpr ⟨Bua, hv, hBuac⟩, huaU'⟩⟩; omega
        · exact mem_insert_of_mem h3
      · have hvx0 : v ≠ x0 := fun e => hx0_not_Bua (e ▸ hv)
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
        rw [hW'] at hvW
        rcases (show v = wa ∨ v = wb ∨ v = wc ∨ v = wd by simpa using hvW) with h | h | h | h
        · exact (hwa_not_Bua (h ▸ hv)).elim
        · exact (hwb_not_Bua (h ▸ hv)).elim
        · exact (hwc_not_Bua (h ▸ hv)).elim
        · exact h ▸ mem_insert_self _ _
    have hBub_sub : Bub.1 ⊆ insert wc Y3 := fun v hv => by
      by_cases hvY : v ∈ Y
      · rcases mem_union.mp (hY_part ▸ hvY) with h4 | h3
        · exfalso; have h0 := hY4_tdU0 v h4
          have : 0 < (tc c v ∩ U).card := card_pos.mpr ⟨ub, mem_inter.mpr ⟨mem_tc.mpr ⟨Bub, hv, hBubc⟩, hubU'⟩⟩; omega
        · exact mem_insert_of_mem h3
      · have hvx0 : v ≠ x0 := fun e => hx0_not_Bub (e ▸ hv)
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
        rw [hW'] at hvW
        rcases (show v = wa ∨ v = wb ∨ v = wc ∨ v = wd by simpa using hvW) with h | h | h | h
        · exact (hwa_not_Bub (h ▸ hv)).elim
        · exact (hwb_not_Bub (h ▸ hv)).elim
        · exact h ▸ mem_insert_self _ _
        · exact (hwd_not_Bub (h ▸ hv)).elim
    have hBua_Y3 : 2 ≤ (Bua.1 ∩ Y3).card := by
      have hsub : Bua.1.erase wd ⊆ Bua.1 ∩ Y3 := fun v hv =>
        mem_inter.mpr ⟨(mem_erase.mp hv).2, (mem_insert.mp (hBua_sub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1⟩
      have h3 := (mem_filter.mp Bua.2).2; have hle := card_le_card hsub
      by_cases hwd_in : wd ∈ Bua.1; rw [card_erase_of_mem hwd_in] at hle; omega; rw [erase_eq_of_notMem hwd_in] at hle; omega
    have hBub_Y3 : 2 ≤ (Bub.1 ∩ Y3).card := by
      have hsub : Bub.1.erase wc ⊆ Bub.1 ∩ Y3 := fun v hv =>
        mem_inter.mpr ⟨(mem_erase.mp hv).2, (mem_insert.mp (hBub_sub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1⟩
      have h3 := (mem_filter.mp Bub.2).2; have hle := card_le_card hsub
      by_cases hwc_in : wc ∈ Bub.1; rw [card_erase_of_mem hwc_in] at hle; omega; rw [erase_eq_of_notMem hwc_in] at hle; omega
    have hmeet : (Bua.1 ∩ Y3 ∩ (Bub.1 ∩ Y3)).Nonempty := card_pos.mp (by
      have h := card_union_add_card_inter (Bua.1 ∩ Y3) (Bub.1 ∩ Y3)
      have hle := card_le_card (union_subset (inter_subset_right (s₁ := Bua.1) (s₂ := Y3)) (inter_subset_right (s₁ := Bub.1) (s₂ := Y3)))
      have hY3_3 : Y3.card = 3 := hYc3
      omega)
    obtain ⟨y, hy⟩ := hmeet
    have hyA := (mem_inter.mp (mem_inter.mp hy).1).1
    have hyB := (mem_inter.mp (mem_inter.mp hy).2).1
    have hy3 := (mem_inter.mp (mem_inter.mp hy).1).2
    have hyY := (mem_inter.mp hy3).2; have hey := mem_nb.mp (mem_inter.mp hy3).1
    have hu0y : u0 ∈ used c A y := (mem_union.mp (no_add hA hmin hey ▸ mem_univ u0)).resolve_left hu0_not_wc
    have huay : ua ∈ tc c y := mem_tc.mpr ⟨Bua, hyA, hBuac⟩
    have huby : ub ∈ tc c y := mem_tc.mpr ⟨Bub, hyB, hBubc⟩
    have hUsub : U ⊆ used c A y := fun u hu => by
      rw [hU'] at hu; rcases (show u = u0 ∨ u = ua ∨ u = ub by simpa using hu) with rfl | rfl | rfl
      · exact hu0y
      · exact mem_union_left _ huay
      · exact mem_union_left _ huby
    have husedU3 : (used c A y ∩ U).card = 3 := by rw [inter_eq_right.mpr hUsub]; exact hU3
    have htcU2 : 2 ≤ (tc c y ∩ U).card := by
      have hsub : ({ua, ub} : Finset I) ⊆ tc c y ∩ U := fun j hj => by
        rcases (show j = ua ∨ j = ub by simpa using hj) with h | h
        · rw [h]; exact mem_inter.mpr ⟨huay, huaU'⟩
        · rw [h]; exact mem_inter.mpr ⟨huby, hubU'⟩
      have := card_le_card hsub; rw [card_pair hab_i] at this; exact this
    have hnbW1 : 1 ≤ (nb E y ∩ W).card := card_pos.mpr ⟨wc, mem_inter.mpr ⟨mem_nb.mpr (pair_comm wc y ▸ hey), hwcW⟩⟩
    have hbd : (nb E y ∩ W).card + (used c A y ∩ U).card + (tc c y ∩ U).card ≤ 4 :=
      x0_full_Y_deg_U_bound hM hc hA hF3 hfull y hyY
    omega

private lemma x0_full_W_s6_kill_34 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hrx0 : rdeg M A x0 = 7)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i)
    {B0 : ↑(Triples M)} {w1 w2 wp wq x12 : V} {u0 up uq : I}
    (hx0B0 : x0 ∈ B0.1) (hB0_eq : B0.1 = {x0, w1, w2}) (hB0c : c B0 = u0)
    (hWeq : (univ : B) \ insert x0 (nb (remaining M A) x0) = {w1, w2, wp, wq})
    (hU' : used c A x0 = {u0, up, uq})
    (hw12 : w1 ≠ w2) (h0p : u0 ≠ up) (h0q : u0 ≠ uq) (hpq : up ≠ uq)
    (hU3 : (used c A x0).card = 3) (hF3 : ((univ : Finset I) \ used c A x0).card = 3)
    (hx12_in : x12 ∈ ({w1, w2} : B)) (hr12 : rdeg M A x12 = 6)
    (hnb12_W0 : (nb (remaining M A) x12 ∩ ((univ : B) \ insert x0 (nb (remaining M A) x0))).card = 0)
    (hY12_6 : (nb (remaining M A) x12 ∩ nb (remaining M A) x0).card = 6)
    (hpp : (({x0, wp} : B), up) ∈ A) (hqq : (({x0, wq} : B), uq) ∈ A)
    (hu0_p : u0 ∈ used c A wp) (hdisj_upq : Disjoint (used c A wp) (used c A wq))
    (hdisj_Ypq : Disjoint (nb (remaining M A) wp ∩ nb (remaining M A) x0) (nb (remaining M A) wq ∩ nb (remaining M A) x0))
    (hYp3 : 3 ≤ (nb (remaining M A) wp ∩ nb (remaining M A) x0).card)
    (hYq3 : 3 ≤ (nb (remaining M A) wq ∩ nb (remaining M A) x0).card) : False := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let U := used c A x0
  change W = {w1, w2, wp, wq} at hWeq; change U = {u0, up, uq} at hU'
  change U.card = 3 at hU3; have F_card : ((univ : Finset I) \ U).card = 3 := hF3
  change (nb E x12 ∩ W).card = 0 at hnb12_W0
  change (nb E x12 ∩ Y).card = 6 at hY12_6
  change Disjoint (nb E wp ∩ Y) (nb E wq ∩ Y) at hdisj_Ypq
  change 3 ≤ (nb E wp ∩ Y).card at hYp3
  change 3 ≤ (nb E wq ∩ Y).card at hYq3
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  have hw1W : w1 ∈ W := by rw [hWeq]; simp
  have hw2W : w2 ∈ W := by rw [hWeq]; simp
  have hwpW : wp ∈ W := by rw [hWeq]; simp
  have hwqW : wq ∈ W := by rw [hWeq]; simp
  have hx12W : x12 ∈ W := by rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h | h; exact h ▸ hw1W; exact h ▸ hw2W
  have hu0U : u0 ∈ U := by rw [hU']; simp
  have hupU : up ∈ U := by rw [hU']; simp
  have huqU : uq ∈ U := by rw [hU']; simp
  have hWx0 : ∀ w ∈ W, w ≠ x0 := fun w hw e => (mem_sdiff.mp hw).2 (e ▸ mem_insert_self _ _)
  have hw1B0 : w1 ∈ B0.1 := by simp [hB0_eq]
  have hw2B0 : w2 ∈ B0.1 := by simp [hB0_eq]
  have hx12B0 : x12 ∈ B0.1 := by rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h | h; exact h ▸ hw1B0; exact h ▸ hw2B0
  have hup_p : up ∈ used c A wp := mem_union_right _ (mem_pc.mpr ⟨({x0, wp}, up), hpp, by simp, rfl⟩)
  have huq_q : uq ∈ used c A wq := mem_union_right _ (mem_pc.mpr ⟨({x0, wq}, uq), hqq, by simp, rfl⟩)
  have hu0_nq : u0 ∉ used c A wq := disjoint_left.mp hdisj_upq hu0_p
  have hup_nq : up ∉ used c A wq := disjoint_left.mp hdisj_upq hup_p
  have huq_np : uq ∉ used c A wp := disjoint_right.mp hdisj_upq huq_q
  have hu0_12 : u0 ∈ used c A x12 := mem_union_left _ (mem_tc.mpr ⟨B0, hx12B0, hB0c⟩)
  have h12_q_ne : ((nb E x12 ∩ Y) ∩ (nb E wq ∩ Y)).Nonempty := card_pos.mp (by
    have h := card_union_add_card_inter (nb E x12 ∩ Y) (nb E wq ∩ Y)
    have hle := card_le_card (union_subset (inter_subset_right (s₁ := nb E x12) (s₂ := Y)) (inter_subset_right (s₁ := nb E wq) (s₂ := Y)))
    omega)
  obtain ⟨yq, hyq⟩ := h12_q_ne
  have hyq12 := (mem_inter.mp hyq).1; have hyqq := (mem_inter.mp hyq).2
  have hyqY := (mem_inter.mp hyq12).2
  have hu0_yq : u0 ∈ used c A yq := (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hyqq).1) ▸ mem_univ u0)).resolve_left hu0_nq
  have hup_yq : up ∈ used c A yq := (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hyqq).1) ▸ mem_univ up)).resolve_left hup_nq
  have huq_not_yq : uq ∉ used c A yq := fun h => by
    have hUsub : U ⊆ used c A yq := fun u hu => by rw [hU'] at hu; rcases (show u = u0 ∨ u = up ∨ u = uq by simpa using hu) with rfl | rfl | rfl <;> assumption
    have husedU3 : (used c A yq ∩ U).card = 3 := by rw [inter_eq_right.mpr hUsub]; exact hU3
    have hne : x12 ≠ wq := fun e => hu0_nq (e ▸ hu0_12)
    have hnbW2 : 2 ≤ (nb E yq ∩ W).card := by
      have hsub : ({x12, wq} : B) ⊆ nb E yq ∩ W := fun v hv => by
        rcases (show v = x12 ∨ v = wq by simpa using hv) with h | h
        · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm x12 yq ▸ mem_nb.mp (mem_inter.mp hyq12).1), hx12W⟩
        · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm wq yq ▸ mem_nb.mp (mem_inter.mp hyqq).1), hwqW⟩
      have := card_le_card hsub; rw [card_pair hne] at this; exact this
    have hbd : (nb E yq ∩ W).card + (used c A yq ∩ U).card + (tc c yq ∩ U).card ≤ 4 :=
      x0_full_Y_deg_U_bound hM hc hA F_card hfull yq hyqY
    omega
  have huq_12 : uq ∈ used c A x12 := (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hyq12).1) ▸ mem_univ uq)).resolve_right huq_not_yq
  by_cases hup_12 : up ∈ used c A x12
  · have hU12_le := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 x12 (hWx0 x12 hx12W) hr12).2
    have htd12_le := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 x12 (hWx0 x12 hx12W) hr12).1
    have hU12_eq : used c A x12 = U := (eq_of_subset_of_card_le (fun u hu => by
      rw [hU'] at hu; rcases (show u = u0 ∨ u = up ∨ u = uq by simpa using hu) with rfl | rfl | rfl <;> assumption)
      (by rw [hU3]; exact hU12_le)).symm
    have huc12 := used_card hc hA x12; rw [hU12_eq, hU3] at huc12
    have hsp12 := residual_split hA x12
    have htd1 : 1 ≤ td M x12 := card_pos.mpr ⟨B0.1, mem_filter.mpr ⟨B0.2, hx12B0⟩⟩
    have hno_tri_p : ∀ T : ↑(Triples M), x12 ∈ T.1 → wp ∉ T.1 := fun T hxT hwpT => by
      have hcTU : c T ∈ U := hU12_eq ▸ mem_union_left _ (mem_tc.mpr ⟨T, hxT, rfl⟩)
      rw [hU'] at hcTU
      rcases (show c T = u0 ∨ c T = up ∨ c T = uq by simpa using hcTU) with h0 | hp | hq
      · have hTB0 : T = B0 := by by_contra hne; exact hc T B0 hne ⟨x12, mem_inter.mpr ⟨hxT, hx12B0⟩⟩ (h0.trans hB0c.symm)
        exact lin_disj_pair_triple hL hM (hWx0 wp hwpW).symm hx0B0 (hTB0 ▸ hwpT) (hA.1 _ hpp).1
      · exact disjoint_left.mp ((hA.1 _ hpp).2 T hp) hwpT (by simp)
      · exact huq_np (mem_union_left _ (mem_tc.mpr ⟨T, hwpT, hq⟩))
    have hno_tri_q : ∀ T : ↑(Triples M), x12 ∈ T.1 → wq ∉ T.1 := fun T hxT hwqT => by
      have hcTU : c T ∈ U := hU12_eq ▸ mem_union_left _ (mem_tc.mpr ⟨T, hxT, rfl⟩)
      rw [hU'] at hcTU
      rcases (show c T = u0 ∨ c T = up ∨ c T = uq by simpa using hcTU) with h0 | hp | hq
      · have hTB0 : T = B0 := by by_contra hne; exact hc T B0 hne ⟨x12, mem_inter.mpr ⟨hxT, hx12B0⟩⟩ (h0.trans hB0c.symm)
        exact lin_disj_pair_triple hL hM (hWx0 wq hwqW).symm hx0B0 (hTB0 ▸ hwqT) (hA.1 _ hqq).1
      · exact hup_nq (mem_union_left _ (mem_tc.mpr ⟨T, hwqT, hp⟩))
      · exact disjoint_left.mp ((hA.1 _ hqq).2 T hq) hwqT (by simp)
    have hwp_ne12 : wp ≠ x12 := fun e => lin_disj_pair_triple hL hM (hWx0 wp hwpW).symm hx0B0 (e ▸ hx12B0) (hA.1 _ hpp).1
    have hwq_ne12 : wq ≠ x12 := fun e => lin_disj_pair_triple hL hM (hWx0 wq hwqW).symm hx0B0 (e ▸ hx12B0) (hA.1 _ hqq).1
    have hwp_ne_wq : wp ≠ wq := fun e => hup_nq (e ▸ hup_p)
    have hnotEp : ({x12, wp} : B) ∉ E := fun hE => by
      have : wp ∈ nb E x12 ∩ W := mem_inter.mpr ⟨mem_nb.mpr hE, hwpW⟩
      rw [card_eq_zero.mp hnb12_W0] at this; exact notMem_empty _ this
    have hnotEq : ({x12, wq} : B) ∉ E := fun hE => by
      have : wq ∈ nb E x12 ∩ W := mem_inter.mpr ⟨mem_nb.mpr hE, hwqW⟩
      rw [card_eq_zero.mp hnb12_W0] at this; exact notMem_empty _ this
    have hnot_Pp : ({x12, wp} : B) ∉ Pairs M := fun hPp => by
      have hinA : ({x12, wp} : B) ∈ A.image Prod.fst := by by_contra h; exact hnotEp (mem_sdiff.mpr ⟨hPp, h⟩)
      obtain ⟨q1, hq1A, hq1e⟩ := mem_image.mp hinA
      have hq1U : q1.2 ∈ U := hU12_eq ▸ mem_union_right _ (mem_pc.mpr ⟨q1, hq1A, hq1e ▸ by simp, rfl⟩)
      rw [hU'] at hq1U
      rcases (show q1.2 = u0 ∨ q1.2 = up ∨ q1.2 = uq by simpa using hq1U) with h0 | hp | hq
      · exact disjoint_left.mp ((hA.1 q1 hq1A).2 B0 (hB0c.trans h0.symm)) hx12B0 (hq1e ▸ by simp)
      · have hne : q1 ≠ ({x0, wp}, up) := fun eq => by
          have h1 : q1.1 = {x0, wp} := congrArg Prod.fst eq
          have : x12 ∈ ({x0, wp} : B) := h1 ▸ (hq1e.symm ▸ (by simp : x12 ∈ ({x12, wp} : B)))
          rcases (show x12 = x0 ∨ x12 = wp by simpa using this) with h1 | h2
          · exact hWx0 x12 hx12W h1
          · exact hwp_ne12 h2.symm
        exact disjoint_left.mp ((hA.2 q1 hq1A ({x0, wp}, up) hpp hne).2 hp) (hq1e.symm ▸ (by simp : wp ∈ ({x12, wp} : B))) (by simp)
      · exact huq_np (mem_union_right _ (mem_pc.mpr ⟨q1, hq1A, hq1e.symm ▸ (by simp : wp ∈ ({x12, wp} : B)), hq⟩))
    have hnot_Pq : ({x12, wq} : B) ∉ Pairs M := fun hPq => by
      have hinA : ({x12, wq} : B) ∈ A.image Prod.fst := by by_contra h; exact hnotEq (mem_sdiff.mpr ⟨hPq, h⟩)
      obtain ⟨q2, hq2A, hq2e⟩ := mem_image.mp hinA
      have hq2U : q2.2 ∈ U := hU12_eq ▸ mem_union_right _ (mem_pc.mpr ⟨q2, hq2A, hq2e.symm ▸ (by simp : x12 ∈ ({x12, wq} : B)), rfl⟩)
      rw [hU'] at hq2U
      rcases (show q2.2 = u0 ∨ q2.2 = up ∨ q2.2 = uq by simpa using hq2U) with h0 | hp | hq
      · exact disjoint_left.mp ((hA.1 q2 hq2A).2 B0 (hB0c.trans h0.symm)) hx12B0 (hq2e.symm ▸ (by simp : x12 ∈ ({x12, wq} : B)))
      · exact hup_nq (mem_union_right _ (mem_pc.mpr ⟨q2, hq2A, hq2e.symm ▸ (by simp : wq ∈ ({x12, wq} : B)), hp⟩))
      · have hne : q2 ≠ ({x0, wq}, uq) := fun eq => by
          have h1 : q2.1 = {x0, wq} := congrArg Prod.fst eq
          have : x12 ∈ ({x0, wq} : B) := h1 ▸ (hq2e.symm ▸ (by simp : x12 ∈ ({x12, wq} : B)))
          rcases (show x12 = x0 ∨ x12 = wq by simpa using this) with h1 | h2
          · exact hWx0 x12 hx12W h1
          · exact hwq_ne12 h2.symm
        exact disjoint_left.mp ((hA.2 q2 hq2A ({x0, wq}, uq) hqq hne).2 hq) (hq2e.symm ▸ (by simp : wq ∈ ({x12, wq} : B))) (by simp)
    have hvb_L := QuadCore.vertexBudget hM x12
    have hpd_eq : pd M x12 = pairDegree M x12 := by simp only [pd, PairDegree, Pairs, pairDegree, filter_filter]
    have htd_le_ld : td M x12 ≤ largeDegree L x12 := by
      simp only [td, PairDegree, Triples, largeDegree, filter_filter]
      exact card_le_card (filter_subset_filter _ (QuadCore.subset hM))
    by_cases htd2 : td M x12 = 2
    · have hq12_0 : (M.filter fun b => b.card = 4 ∧ x12 ∈ b).card = 0 := by
        have hdbq := d_bound_quad hM x12; omega
      obtain ⟨T, h1, h2⟩ := (full_partition_of_tight hL hM (by omega) hq12_0 wp hwp_ne12).resolve_left hnot_Pp
      exact hno_tri_p T h1 h2
    · have htd1_eq : td M x12 = 1 := by omega
      have hpd8 : pd M x12 = 8 := by omega
      have hld1 : largeDegree L x12 = 1 := by omega
      have hB0_card3 : B0.1.card = 3 := by
        rw [hB0_eq, card_insert_of_notMem (by simp [(hWx0 w1 hw1W).symm, (hWx0 w2 hw2W).symm]), card_pair hw12]
      have hL_tri_eq : (L.filter fun b => 3 ≤ b.card ∧ x12 ∈ b) = {B0.1} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp B0.2).1, (mem_filter.mp B0.2).2, hx12B0⟩))
        (by rw [card_singleton]; exact hld1.le)).symm
      have hqdL0 : quadDegree L x12 = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun b hb => by
        obtain ⟨hbL, hb4, hxb⟩ := mem_filter.mp hb
        have hbB0 : b = B0.1 := mem_singleton.mp (hL_tri_eq ▸ mem_filter.mpr ⟨hbL, by omega, hxb⟩)
        rw [hbB0] at hb4; omega)
      have hpdL9 : pairDegree L x12 = 9 := by have := QuadFrame.vertexBudget hL x12; omega
      have hPL_pair : ∀ w ∈ ({wp, wq} : B), w ≠ x12 → ({x12, w} : B) ∈ L.filter fun b => b.card = 2 ∧ x12 ∈ b := by
        intro w hw hwx
        obtain ⟨e, heL, hx_e, hw_e⟩ := QuadFrame.cover hL x12 w hwx.symm
        have he2 : e.card = 2 := by
          by_contra hne2
          have he3 : 3 ≤ e.card := by have := QuadFrame.minSize hL e heL; omega
          have heB0 : e = B0.1 := mem_singleton.mp (hL_tri_eq ▸ mem_filter.mpr ⟨heL, he3, hx_e⟩)
          have hwB0 : w ∈ B0.1 := heB0 ▸ hw_e
          rcases (show w = wp ∨ w = wq by simpa using hw) with rfl | rfl
          · exact hno_tri_p B0 hx12B0 hwB0
          · exact hno_tri_q B0 hx12B0 hwB0
        have he_eq : e = {x12, w} := (eq_of_subset_of_card_le (fun z hz => by
          rcases (show z = x12 ∨ z = w by simpa using hz) with rfl | rfl <;> assumption)
          (by rw [card_pair hwx.symm, he2])).symm
        exact mem_filter.mpr ⟨he_eq ▸ heL, card_pair hwx.symm, by simp⟩
      have hsub_M : (M.filter fun b => b.card = 2 ∧ x12 ∈ b) ⊆
          ((L.filter fun b => b.card = 2 ∧ x12 ∈ b).erase ({x12, wp} : B)).erase ({x12, wq} : B) := by
        intro b hb
        obtain ⟨hbM, hb2, hxb⟩ := mem_filter.mp hb
        have hbP : b ∈ Pairs M := mem_filter.mpr ⟨hbM, hb2⟩
        refine mem_erase.mpr ⟨fun e => hnot_Pq (e ▸ hbP), mem_erase.mpr ⟨fun e => hnot_Pp (e ▸ hbP),
          mem_filter.mpr ⟨QuadCore.subset hM hbM, hb2, hxb⟩⟩⟩
      have hne_pq : ({x12, wp} : B) ≠ ({x12, wq} : B) := fun e => by
        have : wp ∈ ({x12, wq} : B) := e ▸ by simp
        rcases (show wp = x12 ∨ wp = wq by simpa using this) with h1 | h2; exact hwp_ne12 h1; exact hwp_ne_wq h2
      have hle := card_le_card hsub_M
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne_pq.symm, hPL_pair wq (by simp) hwq_ne12⟩),
        card_erase_of_mem (hPL_pair wp (by simp) hwp_ne12)] at hle
      change pairDegree M x12 ≤ pairDegree L x12 - 1 - 1 at hle; omega
  · let Ybad := (nb E x12 ∩ Y) ∩ ((nb E wp ∩ Y) ∪ (nb E wq ∩ Y))
    have hYbad_ge5 : 5 ≤ Ybad.card := by
      have hun_card : 6 ≤ ((nb E wp ∩ Y) ∪ (nb E wq ∩ Y)).card := by
        rw [card_union_of_disjoint hdisj_Ypq]; omega
      have h := card_union_add_card_inter (nb E x12 ∩ Y) ((nb E wp ∩ Y) ∪ (nb E wq ∩ Y))
      have hle := card_le_card (union_subset (inter_subset_right (s₁ := nb E x12) (s₂ := Y))
        (union_subset (inter_subset_right (s₁ := nb E wp) (s₂ := Y)) (inter_subset_right (s₁ := nb E wq) (s₂ := Y))))
      change 5 ≤ ((nb E x12 ∩ Y) ∩ ((nb E wp ∩ Y) ∪ (nb E wq ∩ Y))).card
      omega
    have hYbad_td0 : ∀ y ∈ Ybad, (tc c y ∩ U).card = 0 := fun y hy => by
      have hy12 := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy12).2
      rcases mem_union.mp (mem_inter.mp hy).2 with hyp | hyq'
      · have hup_y : up ∈ used c A y := (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hy12).1) ▸ mem_univ up)).resolve_left hup_12
        have huq_y : uq ∈ used c A y := (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hyp).1) ▸ mem_univ uq)).resolve_left huq_np
        have husedU2 : 2 ≤ (used c A y ∩ U).card := by
          have hsub : ({up, uq} : Finset I) ⊆ used c A y ∩ U := fun j hj => by
            rcases (show j = up ∨ j = uq by simpa using hj) with h | h
            · rw [h]; exact mem_inter.mpr ⟨hup_y, hupU⟩
            · rw [h]; exact mem_inter.mpr ⟨huq_y, huqU⟩
          have := card_le_card hsub; rw [card_pair hpq] at this; exact this
        have hne : x12 ≠ wp := fun e => hup_12 (e ▸ hup_p)
        have hnbW2 : 2 ≤ (nb E y ∩ W).card := by
          have hsub : ({x12, wp} : B) ⊆ nb E y ∩ W := fun v hv => by
            rcases (show v = x12 ∨ v = wp by simpa using hv) with h | h
            · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm x12 y ▸ mem_nb.mp (mem_inter.mp hy12).1), hx12W⟩
            · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm wp y ▸ mem_nb.mp (mem_inter.mp hyp).1), hwpW⟩
          have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have hbd : (nb E y ∩ W).card + (used c A y ∩ U).card + (tc c y ∩ U).card ≤ 4 :=
          x0_full_Y_deg_U_bound hM hc hA F_card hfull y hyY
        omega
      · have hu0_y : u0 ∈ used c A y := (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hyq').1) ▸ mem_univ u0)).resolve_left hu0_nq
        have hup_y : up ∈ used c A y := (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hyq').1) ▸ mem_univ up)).resolve_left hup_nq
        have husedU2 : 2 ≤ (used c A y ∩ U).card := by
          have hsub : ({u0, up} : Finset I) ⊆ used c A y ∩ U := fun j hj => by
            rcases (show j = u0 ∨ j = up by simpa using hj) with h | h
            · rw [h]; exact mem_inter.mpr ⟨hu0_y, hu0U⟩
            · rw [h]; exact mem_inter.mpr ⟨hup_y, hupU⟩
          have := card_le_card hsub; rw [card_pair h0p] at this; exact this
        have hne : x12 ≠ wq := fun e => hu0_nq (e ▸ hu0_12)
        have hnbW2 : 2 ≤ (nb E y ∩ W).card := by
          have hsub : ({x12, wq} : B) ⊆ nb E y ∩ W := fun v hv => by
            rcases (show v = x12 ∨ v = wq by simpa using hv) with h | h
            · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm x12 y ▸ mem_nb.mp (mem_inter.mp hy12).1), hx12W⟩
            · rw [h]; exact mem_inter.mpr ⟨mem_nb.mpr (pair_comm wq y ▸ mem_nb.mp (mem_inter.mp hyq').1), hwqW⟩
          have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have hbd : (nb E y ∩ W).card + (used c A y ∩ U).card + (tc c y ∩ U).card ≤ 4 :=
          x0_full_Y_deg_U_bound hM hc hA F_card hfull y hyY
        omega
    obtain ⟨Bup, hBup_m⟩ := card_pos.mp (show 0 < (cblk c up).card by change 0 < csz c up; have := hpos up; omega)
    have hBupc : c Bup = up := (mem_filter.mp hBup_m).2
    obtain ⟨Buq, hBuq_m⟩ := card_pos.mp (show 0 < (cblk c uq).card by change 0 < csz c uq; have := hpos uq; omega)
    have hBuqc : c Buq = uq := (mem_filter.mp hBuq_m).2
    have htd_x0_1 : (ti (M := M) x0).card = 1 := by
      have := d_bound_quad hM x0; have := residual_split hA x0; rw [ti_card]
      have : 1 ≤ td M x0 := card_pos.mpr ⟨B0.1, mem_filter.mpr ⟨B0.2, hx0B0⟩⟩; omega
    have hx0_np : x0 ∉ Bup.1 := fun hx =>
      h0p (hB0c.symm.trans ((congrArg c (Finset.card_le_one.mp htd_x0_1.le B0 (mem_filter.mpr ⟨mem_attach _ _, hx0B0⟩) Bup (mem_filter.mpr ⟨mem_attach _ _, hx⟩))).trans hBupc))
    have hx0_nq : x0 ∉ Buq.1 := fun hx =>
      h0q (hB0c.symm.trans ((congrArg c (Finset.card_le_one.mp htd_x0_1.le B0 (mem_filter.mpr ⟨mem_attach _ _, hx0B0⟩) Buq (mem_filter.mpr ⟨mem_attach _ _, hx⟩))).trans hBuqc))
    have hBup_W_le1 : (Bup.1 ∩ W).card ≤ 1 := by
      have hsub : Bup.1 ∩ W ⊆ ({w1, w2} : B).erase x12 := fun v hv => by
        obtain ⟨hvB, hvW⟩ := mem_inter.mp hv
        have hnv12 : v ≠ x12 := fun e => hup_12 (mem_union_left _ (mem_tc.mpr ⟨Bup, e ▸ hvB, hBupc⟩))
        rw [hWeq] at hvW
        rcases (show v = w1 ∨ v = w2 ∨ v = wp ∨ v = wq by simpa using hvW) with h | h | h | h
        · exact mem_erase.mpr ⟨hnv12, by simp [h]⟩
        · exact mem_erase.mpr ⟨hnv12, by simp [h]⟩
        · exact (disjoint_left.mp ((hA.1 _ hpp).2 Bup hBupc) (h ▸ hvB) (by simp)).elim
        · exact (hup_nq (mem_union_left _ (mem_tc.mpr ⟨Bup, h ▸ hvB, hBupc⟩))).elim
      have := card_le_card hsub; rw [card_erase_of_mem hx12_in, card_pair hw12] at this; exact this
    have hBuq_W_le1 : (Buq.1 ∩ W).card ≤ 1 := by
      have hsub : Buq.1 ∩ W ⊆ Buq.1 ∩ B0.1 := fun v hv => by
        obtain ⟨hvB, hvW⟩ := mem_inter.mp hv
        rw [hWeq] at hvW
        rcases (show v = w1 ∨ v = w2 ∨ v = wp ∨ v = wq by simpa using hvW) with h | h | h | h
        · exact mem_inter.mpr ⟨hvB, h ▸ hw1B0⟩
        · exact mem_inter.mpr ⟨hvB, h ▸ hw2B0⟩
        · exact (huq_np (mem_union_left _ (mem_tc.mpr ⟨Buq, h ▸ hvB, hBuqc⟩))).elim
        · exact (disjoint_left.mp ((hA.1 _ hqq).2 Buq hBuqc) (h ▸ hvB) (by simp)).elim
      have hlin := QuadFrame.linear hL Buq.1 (QuadCore.subset hM (mem_filter.mp Buq.2).1)
        B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1)
        (fun e => h0q.symm (hBuqc.symm.trans ((congrArg c (Subtype.ext e)).trans hB0c)))
      exact (card_le_card hsub).trans hlin
    have hBup_Y_sub : Bup.1 ∩ Y ⊆ Y \ Ybad := fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun hbad => by
      have h0 := hYbad_td0 y hbad
      have : 0 < (tc c y ∩ U).card := card_pos.mpr ⟨up, mem_inter.mpr ⟨mem_tc.mpr ⟨Bup, (mem_inter.mp hy).1, hBupc⟩, hupU⟩⟩; omega⟩
    have hBuq_Y_sub : Buq.1 ∩ Y ⊆ Y \ Ybad := fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun hbad => by
      have h0 := hYbad_td0 y hbad
      have : 0 < (tc c y ∩ U).card := card_pos.mpr ⟨uq, mem_inter.mpr ⟨mem_tc.mpr ⟨Buq, (mem_inter.mp hy).1, hBuqc⟩, huqU⟩⟩; omega⟩
    have hBup_Y2 : 2 ≤ (Bup.1 ∩ Y).card := by
      have hsp : Bup.1 ⊆ (Bup.1 ∩ Y) ∪ (Bup.1 ∩ W) := fun v hv => by
        by_cases hvY : v ∈ Y; exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
        · have hvx0 : v ≠ x0 := fun e => hx0_np (e ▸ hv)
          exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩⟩)
      have h3 := (mem_filter.mp Bup.2).2; have hle := (card_le_card hsp).trans (card_union_le _ _); omega
    have hBuq_Y2 : 2 ≤ (Buq.1 ∩ Y).card := by
      have hsp : Buq.1 ⊆ (Buq.1 ∩ Y) ∪ (Buq.1 ∩ W) := fun v hv => by
        by_cases hvY : v ∈ Y; exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
        · have hvx0 : v ≠ x0 := fun e => hx0_nq (e ▸ hv)
          exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩⟩)
      have h3 := (mem_filter.mp Buq.2).2; have hle := (card_le_card hsp).trans (card_union_le _ _); omega
    have hYrem_le2 : (Y \ Ybad).card ≤ 2 := by
      have hYbad_sub : Ybad ⊆ Y := inter_subset_left.trans inter_subset_right
      rw [card_sdiff_of_subset hYbad_sub, hY7]; omega
    have hBup_eq : Bup.1 ∩ Y = Y \ Ybad := eq_of_subset_of_card_le hBup_Y_sub (by omega)
    have hBuq_eq : Buq.1 ∩ Y = Y \ Ybad := eq_of_subset_of_card_le hBuq_Y_sub (by omega)
    have hYrem_ge2 : 2 ≤ (Y \ Ybad).card := by rw [← hBup_eq]; exact hBup_Y2
    have hlin := QuadFrame.linear hL Bup.1 (QuadCore.subset hM (mem_filter.mp Bup.2).1)
      Buq.1 (QuadCore.subset hM (mem_filter.mp Buq.2).1)
      (fun e => hpq (hBupc.symm.trans ((congrArg c (Subtype.ext e)).trans hBuqc)))
    have hsub : Y \ Ybad ⊆ Bup.1 ∩ Buq.1 := fun y hy =>
      mem_inter.mpr ⟨(mem_inter.mp (hBup_eq.symm ▸ hy)).1, (mem_inter.mp (hBuq_eq.symm ▸ hy)).1⟩
    have := (card_le_card hsub).trans hlin; omega

set_option maxHeartbeats 800000 in
private lemma x0_full_W_s6_kill_ind {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hrx0 : rdeg M A x0 = 7)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i)
    (hgt2 : 2 < (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => rdeg M A w = 6).card)
    (hex_edge : ∀ a ∈ (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => rdeg M A w = 6),
      ∀ b ∈ (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => rdeg M A w = 6),
      ({a, b} : B) ∉ remaining M A) : False := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let U := used c A x0
  let F := (univ : Finset I) \ U
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  obtain ⟨B0, w1, w2, w3, w4, u0, u1, u2, hx0B0, hB0_eq, hB0c, hp1A, hp2A,
    hWeq, hUeq, hw12, hw13, hw14, hw23, hw24, hw34, hu01, hu02, hu12, hU3, hF3, hW4⟩ :=
    x0_full_W_decomp hL hM hx0_pd hc hpos hcsz3 hA hrx0 hfull
  change W = {w1, w2, w3, w4} at hWeq; change U = {u0, u1, u2} at hUeq
  change U.card = 3 at hU3; change F.card = 3 at hF3; change W.card = 4 at hW4
  have hu0U : u0 ∈ U := by rw [hUeq]; simp
  have hu1U : u1 ∈ U := by rw [hUeq]; simp
  have hu2U : u2 ∈ U := by rw [hUeq]; simp
  have hw1W : w1 ∈ W := by rw [hWeq]; simp
  have hw2W : w2 ∈ W := by rw [hWeq]; simp
  have hw3W : w3 ∈ W := by rw [hWeq]; simp
  have hw4W : w4 ∈ W := by rw [hWeq]; simp
  have hWx0 : ∀ w ∈ W, w ≠ x0 := fun w hw e => (mem_sdiff.mp hw).2 (e ▸ mem_insert_self _ _)
  have hWY : ∀ w ∈ W, w ∉ Y := fun w hw hY => (mem_sdiff.mp hw).2 (mem_insert_of_mem hY)
  have hw1B0 : w1 ∈ B0.1 := by simp [hB0_eq]
  have hw2B0 : w2 ∈ B0.1 := by simp [hB0_eq]
  have hw12_notE : ({w1, w2} : B) ∉ E := fun hE => lin_disj_pair_triple hL hM hw12 hw1B0 hw2B0 (mem_sdiff.mp hE).1
  have hu0_w1 : u0 ∈ tc c w1 := mem_tc.mpr ⟨B0, hw1B0, hB0c⟩
  have hu0_w2 : u0 ∈ tc c w2 := mem_tc.mpr ⟨B0, hw2B0, hB0c⟩
  have hu1_w3 : u1 ∈ pc A w3 := mem_pc.mpr ⟨({x0, w3}, u1), hp1A, by simp, rfl⟩
  have hu2_w4 : u2 ∈ pc A w4 := mem_pc.mpr ⟨({x0, w4}, u2), hp2A, by simp, rfl⟩
  have hnb_card_split : ∀ w ∈ W, rdeg M A w = (nb E w ∩ Y).card + (nb E w ∩ W).card := fun w hw => by
    have hsp : nb E w = (nb E w ∩ Y) ∪ (nb E w ∩ W) := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · intro hv; by_cases hvY : v ∈ Y; exact Or.inl ⟨hv, hvY⟩
        · have hvx0 : v ≠ x0 := fun e => by subst e; have h := mem_nb.mp hv; rw [pair_comm] at h; exact hWY w hw (mem_nb.mpr h)
          exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    change PairDegree E w = _
    rw [← nb_card hrem2 w]
    conv_lhs => rw [hsp]
    rw [card_union_of_disjoint (disjoint_left.mpr fun v h1 h2 => hWY v (mem_inter.mp h2).2 (mem_inter.mp h1).2)]
  have hnbW_le_B0 : ∀ w ∈ ({w1, w2} : B), (nb E w ∩ W).card ≤ 2 := fun w hw => by
    have hsub : nb E w ∩ W ⊆ ({w3, w4} : B) := fun v hv => by
      obtain ⟨hve, hvW⟩ := mem_inter.mp hv; rw [hWeq] at hvW
      rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with hv1 | hv2 | hv3 | hv4
      · rcases (show w = w1 ∨ w = w2 by simpa using hw) with hw1' | hw2'
        · exact (not_self_nb w1 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hw1' ▸ hv1 ▸ hve))).1)).elim
        · exact (hw12_notE (pair_comm w2 w1 ▸ hw2' ▸ hv1 ▸ mem_nb.mp hve)).elim
      · rcases (show w = w1 ∨ w = w2 by simpa using hw) with hw1' | hw2'
        · exact (hw12_notE (hw1' ▸ hv2 ▸ mem_nb.mp hve)).elim
        · exact (not_self_nb w2 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hw2' ▸ hv2 ▸ hve))).1)).elim
      · simp [hv3]
      · simp [hv4]
    exact (card_le_card hsub).trans (by rw [card_pair hw34])
  have hnbW_le3 : ∀ w ∈ W, (nb E w ∩ W).card ≤ 3 := fun w hw => by
    have hsub : nb E w ∩ W ⊆ W.erase w := fun v hv =>
      mem_erase.mpr ⟨fun e => not_self_nb w (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ (mem_inter.mp hv).1))).1), (mem_inter.mp hv).2⟩
    have := card_le_card hsub; rw [card_erase_of_mem hw, hW4] at this; exact this
  let S6W := W.filter fun w => rdeg M A w = 6
  have hS6W_gt2 : 2 < S6W.card := hgt2
  have hS6W_sub : S6W ⊆ W := filter_subset _ _
  change ∀ a ∈ S6W, ∀ b ∈ S6W, ({a, b} : B) ∉ E at hex_edge
  have hsum_tcF : 6 ≤ ∑ w ∈ W, (tc c w ∩ F).card := x0_full_sum_tcF_ge6 hL hM hc hcsz3 hA hrx0 hF3 hfull
  have hY_ge5 : ∀ w ∈ S6W, 5 ≤ (nb E w ∩ Y).card := fun w hw => by
    have hwW := hS6W_sub hw
    have hnbW_le1 : (nb E w ∩ W).card ≤ 1 := by
      have hsub : nb E w ∩ W ⊆ W \ S6W := fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hvS => hex_edge w hw v hvS (mem_nb.mp (mem_inter.mp hv).1)⟩
      have := card_le_card hsub; rw [card_sdiff_of_subset hS6W_sub, hW4] at this; omega
    have := hnb_card_split w hwW; have := (mem_filter.mp hw).2; omega
  have hsum_dc : ∑ y ∈ Y, (nb E y ∩ S6W).card = ∑ w ∈ S6W, (nb E w ∩ Y).card := by
    have h1 : ∀ y ∈ Y, (nb E y ∩ S6W).card = ∑ w ∈ S6W, if ({w, y} : B) ∈ E then 1 else 0 := fun y _ => by
      rw [sum_boole, Nat.cast_id]; congr 1; ext w; simp [mem_inter, mem_nb, pair_comm, and_comm]
    have h2 : ∀ w ∈ S6W, (nb E w ∩ Y).card = ∑ y ∈ Y, if ({w, y} : B) ∈ E then 1 else 0 := fun w _ => by
      rw [sum_boole, Nat.cast_id]; congr 1; ext y; simp [mem_inter, mem_nb, and_comm]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hsum_ge15 : 15 ≤ ∑ y ∈ Y, (nb E y ∩ S6W).card := by
    rw [hsum_dc]
    calc 15 ≤ S6W.card * 5 := by omega
      _ = ∑ _w ∈ S6W, 5 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ S6W, (nb E w ∩ Y).card := sum_le_sum hY_ge5
  have hex_y3 : ∃ ystar ∈ Y, 3 ≤ (nb E ystar ∩ S6W).card := by
    by_contra! hle2
    have hsum_le : ∑ y ∈ Y, (nb E y ∩ S6W).card ≤ ∑ _y ∈ Y, 2 := sum_le_sum fun y hy => by have := hle2 y hy; omega
    rw [sum_const, smul_eq_mul, hY7] at hsum_le; omega
  obtain ⟨ystar, hystarY, hystar_ge3⟩ := hex_y3
  have hnbW_y3 : 3 ≤ (nb E ystar ∩ W).card := hystar_ge3.trans (card_le_card (inter_subset_inter (Subset.refl _) hS6W_sub))
  have hbd_y : (nb E ystar ∩ W).card + (used c A ystar ∩ U).card + (tc c ystar ∩ U).card ≤ 4 :=
    x0_full_Y_deg_U_bound hM hc hA hF3 hfull ystar hystarY
  let Ufree := U \ used c A ystar
  have hUfree_ge2 : 2 ≤ Ufree.card := by
    have h := card_sdiff_add_card_inter U (used c A ystar); rw [inter_comm] at h; change 2 ≤ (U \ used c A ystar).card; omega
  let S3 := nb E ystar ∩ S6W
  have hS3_sub : S3 ⊆ S6W := inter_subset_right
  have hS3_W : S3 ⊆ W := hS3_sub.trans hS6W_sub
  have hUfree_in : ∀ w ∈ S3, Ufree ⊆ used c A w := fun w hw u hu =>
    (mem_union.mp (no_add hA hmin (mem_nb.mp (mem_inter.mp hw).1) ▸ mem_univ u)).resolve_left (mem_sdiff.mp hu).2
  have htcF_le1 : ∀ w ∈ S3, (tc c w ∩ F).card ≤ 1 := fun w hw => by
    have hUw3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 w (hWx0 w (hS3_W hw)) (mem_filter.mp (hS3_sub hw)).2).2
    have hsub : Ufree ∪ (tc c w ∩ F) ⊆ used c A w := union_subset (hUfree_in w hw) (inter_subset_left.trans subset_union_left)
    have hdisj : Disjoint Ufree (tc c w ∩ F) := disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_sdiff.mp h1).1
    have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj] at hle; omega
  have hS3_le3 : S3.card ≤ 3 := by
    by_contra! hge4
    have hEq : S3 = W := eq_of_subset_of_card_le hS3_W (by omega)
    have hle : ∑ w ∈ W, (tc c w ∩ F).card ≤ ∑ _w ∈ W, 1 := sum_le_sum fun w hw => htcF_le1 w (hEq.symm ▸ hw)
    rw [sum_const, smul_eq_mul, hW4] at hle; omega
  have hS3_eq3 : S3.card = 3 := by change 3 ≤ S3.card at hystar_ge3; omega
  have hrem1 : (W \ S3).card = 1 := by rw [card_sdiff_of_subset hS3_W, hW4, hS3_eq3]
  obtain ⟨wd, hrem_eq⟩ := card_eq_one.mp hrem1
  have hwdW : wd ∈ W := (mem_sdiff.mp (hrem_eq ▸ mem_singleton_self wd)).1
  have hwd_notS3 : wd ∉ S3 := (mem_sdiff.mp (hrem_eq ▸ mem_singleton_self wd)).2
  have hW_eq_ins : W = insert wd S3 := by
    ext v; constructor
    · intro hv; by_cases h : v ∈ S3; exact mem_insert_of_mem h
      · have : v ∈ W \ S3 := mem_sdiff.mpr ⟨hv, h⟩; rw [hrem_eq] at this; exact mem_insert.mpr (Or.inl (mem_singleton.mp this))
    · intro hv; rcases mem_insert.mp hv with rfl | h; exact hwdW; exact hS3_W h
  have htcF_eq1 : ∀ w ∈ S3, (tc c w ∩ F).card = 1 := fun w hw => by
    by_contra hne
    have h0 : (tc c w ∩ F).card = 0 := by have := htcF_le1 w hw; omega
    have hsum_le : ∑ v ∈ W, (tc c v ∩ F).card ≤ 5 := by
      rw [hW_eq_ins, sum_insert hwd_notS3, ← add_sum_erase S3 _ hw, h0, zero_add]
      have hwd_le : (tc c wd ∩ F).card ≤ 3 := (card_le_card inter_subset_right).trans hF3.le
      have her_le : ∑ v ∈ S3.erase w, (tc c v ∩ F).card ≤ ∑ _v ∈ S3.erase w, 1 :=
        sum_le_sum fun v hv => htcF_le1 v (mem_erase.mp hv).2
      rw [sum_const, smul_eq_mul, card_erase_of_mem hw, hS3_eq3] at her_le; omega
    omega
  have hUfree_eq2 : Ufree.card = 2 := by
    obtain ⟨w0, hw0⟩ := card_pos.mp (show 0 < S3.card by omega)
    have hUw3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 w0 (hWx0 w0 (hS3_W hw0)) (mem_filter.mp (hS3_sub hw0)).2).2
    have hsub : Ufree ∪ (tc c w0 ∩ F) ⊆ used c A w0 := union_subset (hUfree_in w0 hw0) (inter_subset_left.trans subset_union_left)
    have hdisj : Disjoint Ufree (tc c w0 ∩ F) := disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_sdiff.mp h1).1
    have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, htcF_eq1 w0 hw0] at hle; omega
  have hU_used_eq : ∀ w ∈ S3, used c A w ∩ U = Ufree := fun w hw => by
    have hUw3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 w (hWx0 w (hS3_W hw)) (mem_filter.mp (hS3_sub hw)).2).2
    have hsub_u : Ufree ⊆ used c A w ∩ U := subset_inter (hUfree_in w hw) sdiff_subset
    have hsub_all : (used c A w ∩ U) ∪ (tc c w ∩ F) ⊆ used c A w := union_subset inter_subset_left (inter_subset_left.trans subset_union_left)
    have hdisj : Disjoint (used c A w ∩ U) (tc c w ∩ F) := disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hle := card_le_card hsub_all; rw [card_union_of_disjoint hdisj, htcF_eq1 w hw] at hle
    exact (eq_of_subset_of_card_le hsub_u (by omega)).symm
  have hhit_12 : w1 ∈ S3 ∨ w2 ∈ S3 := by
    by_contra! hnot
    have hsub : S3 ⊆ ({w3, w4} : B) := fun v hv => by
      have h := hS3_W hv; rw [hWeq] at h
      rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using h) with h1 | h2 | h3 | h4
      · exact (hnot.1 (h1 ▸ hv)).elim
      · exact (hnot.2 (h2 ▸ hv)).elim
      · simp [h3]
      · simp [h4]
    have := card_le_card hsub; rw [card_pair hw34, hS3_eq3] at this; omega
  have hu0_Ufree : u0 ∈ Ufree := by
    rcases hhit_12 with h1 | h2
    · rw [← hU_used_eq w1 h1]; exact mem_inter.mpr ⟨mem_union_left _ hu0_w1, hu0U⟩
    · rw [← hU_used_eq w2 h2]; exact mem_inter.mpr ⟨mem_union_left _ hu0_w2, hu0U⟩
  have hkill_ind : ∀ (wc : V) (uc : I), wc ∈ S3 → w1 ∈ S3 → w2 ∈ S3 →
      (({x0, wc} : B), uc) ∈ A → uc ∈ Ufree → u0 ≠ uc → wc ≠ w1 → wc ≠ w2 → False := by
    intro wc uc hwcS hw1S hw2S hpcA huc_Uf h0c hcw1 hcw2
    have hw12_pair_in_F : ∀ w ∈ ({w1, w2} : B), w ∈ S3 → ∃ T : ↑(Triples M), w ∈ T.1 ∧ wc ∈ T.1 ∧ c T ∈ F := by
      intro w hw12_m hwS
      have hrw := (mem_filter.mp (hS3_sub hwS)).2; have hwW := hS3_W hwS
      have hwc_ne_w : wc ≠ w := by rcases (show w = w1 ∨ w = w2 by simpa using hw12_m) with h1 | h2; exact h1 ▸ hcw1; exact h2 ▸ hcw2
      have htdw_le := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 w (hWx0 w hwW) hrw).1
      have hUw_le := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 w (hWx0 w hwW) hrw).2
      have hu0_tcw : u0 ∈ tc c w := by rcases (show w = w1 ∨ w = w2 by simpa using hw12_m) with h1 | h2; exact h1 ▸ hu0_w1; exact h2 ▸ hu0_w2
      have htdw_ge2 : 2 ≤ td M w := by
        rw [← tc_card hc w]
        have hsub : insert u0 (tc c w ∩ F) ⊆ tc c w := insert_subset hu0_tcw inter_subset_left
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hu0U), htcF_eq1 w hwS] at hle; exact hle
      have htdw2 : td M w = 2 := by omega
      have hUw3 : (used c A w).card = 3 := by
        have hsub : Ufree ∪ (tc c w ∩ F) ⊆ used c A w := union_subset (hUfree_in w hwS) (inter_subset_left.trans subset_union_left)
        have hdisj : Disjoint Ufree (tc c w ∩ F) := disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_sdiff.mp h1).1
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, hUfree_eq2, htcF_eq1 w hwS] at hle; omega
      have hucw := used_card hc hA w; have hacw1 : ac A w = 1 := by omega
      have hspw := residual_split hA w; have hpdw7 : pd M w = 7 := by omega
      have hdbqw := d_bound_quad hM w; have hqw0 : (M.filter fun b => b.card = 4 ∧ w ∈ b).card = 0 := by omega
      have htcw_eq : tc c w = insert u0 (tc c w ∩ F) := (eq_of_subset_of_card_le
        (insert_subset hu0_tcw inter_subset_left)
        (by rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hu0U), htcF_eq1 w hwS, tc_card hc w, htdw2])).symm
      have huc_not_tcw : uc ∉ tc c w := fun h => by
        rw [htcw_eq] at h
        rcases mem_insert.mp h with h1 | h2; exact h0c h1.symm; exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_sdiff.mp huc_Uf).1
      have huc_pcw : uc ∈ pc A w := (mem_union.mp (hUfree_in w hwS huc_Uf)).resolve_left huc_not_tcw
      obtain ⟨pw, hpwA, hw_pw, hpw_c⟩ := mem_pc.mp huc_pcw
      have hnot_Pair : ({w, wc} : B) ∉ Pairs M := fun hP => by
        have hnotE : ({w, wc} : B) ∉ E := hex_edge w (hS3_sub hwS) wc (hS3_sub hwcS)
        have hinA : ({w, wc} : B) ∈ A.image Prod.fst := by by_contra h; exact hnotE (mem_sdiff.mpr ⟨hP, h⟩)
        obtain ⟨q, hqA, hqe⟩ := mem_image.mp hinA
        have hqeq : q = pw := Finset.card_le_one.mp (show (ai A w).card ≤ 1 by change ac A w ≤ 1; omega)
          q (mem_filter.mpr ⟨hqA, hqe.symm ▸ (by simp : w ∈ ({w, wc} : B))⟩) pw (mem_filter.mpr ⟨hpwA, hw_pw⟩)
        have hwc_pw : wc ∈ pw.1 := hqeq ▸ (hqe.symm ▸ (by simp : wc ∈ ({w, wc} : B)))
        have hp_ne : pw ≠ ({x0, wc}, uc) := fun eq => by
          have h1 : pw.1 = {x0, wc} := congrArg Prod.fst eq
          have : w ∈ ({x0, wc} : B) := h1 ▸ hw_pw
          rcases (show w = x0 ∨ w = wc by simpa using this) with h1 | h2; exact hWx0 w hwW h1; exact hwc_ne_w h2.symm
        exact disjoint_left.mp ((hA.2 pw hpwA ({x0, wc}, uc) hpcA hp_ne).2 hpw_c) hwc_pw (by simp)
      obtain ⟨T, hwT, hwcT⟩ := (full_partition_of_tight hL hM (by omega) hqw0 wc hwc_ne_w).resolve_left hnot_Pair
      have hcTF : c T ∈ F := by
        have hcT_tc : c T ∈ tc c w := mem_tc.mpr ⟨T, hwT, rfl⟩
        rw [htcw_eq] at hcT_tc
        rcases mem_insert.mp hcT_tc with h0 | hF
        · exfalso
          have hwB0 : w ∈ B0.1 := by rcases (show w = w1 ∨ w = w2 by simpa using hw12_m) with h1 | h2; exact h1 ▸ hw1B0; exact h2 ▸ hw2B0
          have hTB0 : T = B0 := by by_contra hne; exact hc T B0 hne ⟨w, mem_inter.mpr ⟨hwT, hwB0⟩⟩ (h0.trans hB0c.symm)
          exact lin_disj_pair_triple hL hM (hWx0 wc (hS3_W hwcS)).symm hx0B0 (hTB0 ▸ hwcT) (hA.1 _ hpcA).1
        · exact (mem_inter.mp hF).2
      exact ⟨T, hwT, hwcT, hcTF⟩
    obtain ⟨T1, hw1_T1, hwc_T1, hT1F⟩ := hw12_pair_in_F w1 (by simp) hw1S
    obtain ⟨T2, hw2_T2, hwc_T2, hT2F⟩ := hw12_pair_in_F w2 (by simp) hw2S
    have hc12 : c T1 = c T2 := Finset.card_le_one.mp (show (tc c wc ∩ F).card ≤ 1 by rw [htcF_eq1 wc hwcS])
      (c T1) (mem_inter.mpr ⟨mem_tc.mpr ⟨T1, hwc_T1, rfl⟩, hT1F⟩)
      (c T2) (mem_inter.mpr ⟨mem_tc.mpr ⟨T2, hwc_T2, rfl⟩, hT2F⟩)
    have hT12 : T1 = T2 := by by_contra hne; exact hc T1 T2 hne ⟨wc, mem_inter.mpr ⟨hwc_T1, hwc_T2⟩⟩ hc12
    have hneB0 : T1.1 ≠ B0.1 := fun e => by
      have hcT1 : c T1 = u0 := (congrArg c (Subtype.ext e)).trans hB0c
      exact (mem_sdiff.mp hT1F).2 (hcT1.symm ▸ hu0U)
    have hlin := QuadFrame.linear hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1)
      B0.1 (QuadCore.subset hM (mem_filter.mp B0.2).1) hneB0
    have h12 : ({w1, w2} : B) ⊆ T1.1 ∩ B0.1 := fun v hv => by
      rcases (show v = w1 ∨ v = w2 by simpa using hv) with h1 | h2
      · rw [h1]; exact mem_inter.mpr ⟨hw1_T1, hw1B0⟩
      · rw [h2]; exact mem_inter.mpr ⟨hT12 ▸ hw2_T2, hw2B0⟩
    have := (card_le_card h12).trans hlin; rw [card_pair hw12] at this; omega
  have hwdW' := hwdW; rw [hWeq] at hwdW'
  rcases (show wd = w1 ∨ wd = w2 ∨ wd = w3 ∨ wd = w4 by simpa using hwdW') with h1 | h2 | h3 | h4
  · have hw3S : w3 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw3W)).resolve_left (h1 ▸ hw13.symm)
    have hw4S : w4 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw4W)).resolve_left (h1 ▸ hw14.symm)
    have hu1_Uf : u1 ∈ Ufree := hU_used_eq w3 hw3S ▸ mem_inter.mpr ⟨mem_union_right _ hu1_w3, hu1U⟩
    have hu2_Uf : u2 ∈ Ufree := hU_used_eq w4 hw4S ▸ mem_inter.mpr ⟨mem_union_right _ hu2_w4, hu2U⟩
    have hsub : U ⊆ Ufree := fun u hu => by rw [hUeq] at hu; rcases (show u = u0 ∨ u = u1 ∨ u = u2 by simpa using hu) with rfl | rfl | rfl <;> assumption
    have := card_le_card hsub; omega
  · have hw3S : w3 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw3W)).resolve_left (h2 ▸ hw23.symm)
    have hw4S : w4 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw4W)).resolve_left (h2 ▸ hw24.symm)
    have hu1_Uf : u1 ∈ Ufree := hU_used_eq w3 hw3S ▸ mem_inter.mpr ⟨mem_union_right _ hu1_w3, hu1U⟩
    have hu2_Uf : u2 ∈ Ufree := hU_used_eq w4 hw4S ▸ mem_inter.mpr ⟨mem_union_right _ hu2_w4, hu2U⟩
    have hsub : U ⊆ Ufree := fun u hu => by rw [hUeq] at hu; rcases (show u = u0 ∨ u = u1 ∨ u = u2 by simpa using hu) with rfl | rfl | rfl <;> assumption
    have := card_le_card hsub; omega
  · have hw1S : w1 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw1W)).resolve_left (h3 ▸ hw13)
    have hw2S : w2 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw2W)).resolve_left (h3 ▸ hw23)
    have hw4S : w4 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw4W)).resolve_left (h3 ▸ hw34.symm)
    have hu2_Uf : u2 ∈ Ufree := hU_used_eq w4 hw4S ▸ mem_inter.mpr ⟨mem_union_right _ hu2_w4, hu2U⟩
    exact hkill_ind w4 u2 hw4S hw1S hw2S hp2A hu2_Uf hu02 hw14.symm hw24.symm
  · have hw1S : w1 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw1W)).resolve_left (h4 ▸ hw14)
    have hw2S : w2 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw2W)).resolve_left (h4 ▸ hw24)
    have hw3S : w3 ∈ S3 := (mem_insert.mp (hW_eq_ins ▸ hw3W)).resolve_left (h4 ▸ hw34)
    have hu1_Uf : u1 ∈ Ufree := hU_used_eq w3 hw3S ▸ mem_inter.mpr ⟨mem_union_right _ hu1_w3, hu1U⟩
    exact hkill_ind w3 u1 hw3S hw1S hw2S hp1A hu1_Uf hu01 hw13.symm hw23.symm


set_option maxHeartbeats 1200000 in
private lemma x0_full_W_s6_le2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hrx0 : rdeg M A x0 = 7)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i) :
    (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => rdeg M A w = 6).card ≤ 2 := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let U := used c A x0
  let F := (univ : Finset I) \ U
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  obtain ⟨B0, w1, w2, w3, w4, u0, u1, u2, hx0B0, hB0_eq, hB0c, hp1A, hp2A,
    hWeq, hUeq, hw12, hw13, hw14, hw23, hw24, hw34, hu01, hu02, hu12, hU3, hF3, hW4⟩ :=
    x0_full_W_decomp hL hM hx0_pd hc hpos hcsz3 hA hrx0 hfull
  change W = {w1, w2, w3, w4} at hWeq; change U = {u0, u1, u2} at hUeq
  change U.card = 3 at hU3; change F.card = 3 at hF3; change W.card = 4 at hW4
  have hu0U : u0 ∈ U := by rw [hUeq]; simp
  have hu1U : u1 ∈ U := by rw [hUeq]; simp
  have hu2U : u2 ∈ U := by rw [hUeq]; simp
  have hw1W : w1 ∈ W := by rw [hWeq]; simp
  have hw2W : w2 ∈ W := by rw [hWeq]; simp
  have hw3W : w3 ∈ W := by rw [hWeq]; simp
  have hw4W : w4 ∈ W := by rw [hWeq]; simp
  have hWx0 : ∀ w ∈ W, w ≠ x0 := fun w hw e => (mem_sdiff.mp hw).2 (e ▸ mem_insert_self _ _)
  have hWY : ∀ w ∈ W, w ∉ Y := fun w hw hY => (mem_sdiff.mp hw).2 (mem_insert_of_mem hY)
  have hw1B0 : w1 ∈ B0.1 := by simp [hB0_eq]
  have hw2B0 : w2 ∈ B0.1 := by simp [hB0_eq]
  have hw12_notE : ({w1, w2} : B) ∉ E := fun hE => lin_disj_pair_triple hL hM hw12 hw1B0 hw2B0 (mem_sdiff.mp hE).1
  have hu0_w1 : u0 ∈ tc c w1 := mem_tc.mpr ⟨B0, hw1B0, hB0c⟩
  have hu0_w2 : u0 ∈ tc c w2 := mem_tc.mpr ⟨B0, hw2B0, hB0c⟩
  have hu1_w3 : u1 ∈ pc A w3 := mem_pc.mpr ⟨({x0, w3}, u1), hp1A, by simp, rfl⟩
  have hu2_w4 : u2 ∈ pc A w4 := mem_pc.mpr ⟨({x0, w4}, u2), hp2A, by simp, rfl⟩
  have hnb_card_split : ∀ w ∈ W, rdeg M A w = (nb E w ∩ Y).card + (nb E w ∩ W).card := fun w hw => by
    have hsp : nb E w = (nb E w ∩ Y) ∪ (nb E w ∩ W) := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · intro hv; by_cases hvY : v ∈ Y; exact Or.inl ⟨hv, hvY⟩
        · have hvx0 : v ≠ x0 := fun e => by subst e; have h := mem_nb.mp hv; rw [pair_comm] at h; exact hWY w hw (mem_nb.mpr h)
          exact Or.inr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    change PairDegree E w = _
    rw [← nb_card hrem2 w]
    conv_lhs => rw [hsp]
    rw [card_union_of_disjoint (disjoint_left.mpr fun v h1 h2 => hWY v (mem_inter.mp h2).2 (mem_inter.mp h1).2)]
  have hnbW_le_B0 : ∀ w ∈ ({w1, w2} : B), (nb E w ∩ W).card ≤ 2 := fun w hw => by
    have hsub : nb E w ∩ W ⊆ ({w3, w4} : B) := fun v hv => by
      obtain ⟨hve, hvW⟩ := mem_inter.mp hv; rw [hWeq] at hvW
      rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with hv1 | hv2 | hv3 | hv4
      · rcases (show w = w1 ∨ w = w2 by simpa using hw) with hw1' | hw2'
        · exact (not_self_nb w1 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hw1' ▸ hv1 ▸ hve))).1)).elim
        · exact (hw12_notE (pair_comm w2 w1 ▸ hw2' ▸ hv1 ▸ mem_nb.mp hve)).elim
      · rcases (show w = w1 ∨ w = w2 by simpa using hw) with hw1' | hw2'
        · exact (hw12_notE (hw1' ▸ hv2 ▸ mem_nb.mp hve)).elim
        · exact (not_self_nb w2 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hw2' ▸ hv2 ▸ hve))).1)).elim
      · simp [hv3]
      · simp [hv4]
    exact (card_le_card hsub).trans (by rw [card_pair hw34])
  have hnbW_le3 : ∀ w ∈ W, (nb E w ∩ W).card ≤ 3 := fun w hw => by
    have hsub : nb E w ∩ W ⊆ W.erase w := fun v hv =>
      mem_erase.mpr ⟨fun e => not_self_nb w (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ (mem_inter.mp hv).1))).1), (mem_inter.mp hv).2⟩
    have := card_le_card hsub; rw [card_erase_of_mem hw, hW4] at this; exact this
  by_contra! hgt2
  let S6W := W.filter fun w => rdeg M A w = 6
  have hS6W_gt2 : 2 < S6W.card := hgt2
  have hS6W_sub : S6W ⊆ W := filter_subset _ _
  by_cases hex_edge : ∃ a ∈ S6W, ∃ b ∈ S6W, ({a, b} : B) ∈ E
  · obtain ⟨a, haS, b, hbS, he_ab⟩ := hex_edge
    have haW := hS6W_sub haS; have hbW := hS6W_sub hbS
    have hab_ne : a ≠ b := mem_pair_ne (mem_sdiff.mp he_ab).1
    have hcase_edge : ∀ (x12 x34 : V), x12 ∈ S6W → x34 ∈ S6W →
        x12 ∈ ({w1, w2} : B) → ({x12, x34} : B) ∈ E → False := by
      intro x12 x34 hx12S hx34S hx12_in he12
      have hx12W := hS6W_sub hx12S; have hx34W := hS6W_sub hx34S
      have hr12 := (mem_filter.mp hx12S).2; have hr34 := (mem_filter.mp hx34S).2
      have hx34_in : x34 ∈ ({w3, w4} : B) := by
        have hW_mem := hx34W; rw [hWeq] at hW_mem
        rcases (show x34 = w1 ∨ x34 = w2 ∨ x34 = w3 ∨ x34 = w4 by simpa using hW_mem) with h | h | h | h
        · exfalso; rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2
          · exact not_self_nb w1 (mem_nb.mpr (mem_sdiff.mp (h1 ▸ h ▸ he12)).1)
          · exact hw12_notE (pair_comm w2 w1 ▸ h2 ▸ h ▸ he12)
        · exfalso; rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2
          · exact hw12_notE (h1 ▸ h ▸ he12)
          · exact not_self_nb w2 (mem_nb.mpr (mem_sdiff.mp (h2 ▸ h ▸ he12)).1)
        · simp [h]
        · simp [h]
      have hdisj : Disjoint (nb E x12 ∩ Y) (nb E x34 ∩ Y) :=
        x0_full_disj_nbY_of_s6W_edge hM huniq hc hA hmin hF3 hfull hx12W hx34W hr12 hr34 he12
      have h4 : 4 ≤ (nb E x12 ∩ Y).card := by have := hnb_card_split x12 hx12W; have := hnbW_le_B0 x12 hx12_in; omega
      have h3 : 3 ≤ (nb E x34 ∩ Y).card := by have := hnb_card_split x34 hx34W; have := hnbW_le3 x34 hx34W; omega
      have hle7 := card_le_card (union_subset (inter_subset_right (s₁ := nb E x12) (s₂ := Y)) (inter_subset_right (s₁ := nb E x34) (s₂ := Y)))
      rw [card_union_of_disjoint hdisj, hY7] at hle7
      have hW12_2 : (nb E x12 ∩ W).card = 2 := by have := hnb_card_split x12 hx12W; omega
      have hW34_3 : (nb E x34 ∩ W).card = 3 := by have := hnb_card_split x34 hx34W; omega
      have hnb12_eq : nb E x12 ∩ W = {w3, w4} := eq_of_subset_of_card_le (fun v hv => by
        obtain ⟨hve, hvW⟩ := mem_inter.mp hv; rw [hWeq] at hvW
        rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with hv1 | hv2 | hv3 | hv4
        · rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2
          · exact (not_self_nb w1 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (h1 ▸ hv1 ▸ hve))).1)).elim
          · exact (hw12_notE (pair_comm w2 w1 ▸ h2 ▸ hv1 ▸ mem_nb.mp hve)).elim
        · rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2
          · exact (hw12_notE (h1 ▸ hv2 ▸ mem_nb.mp hve)).elim
          · exact (not_self_nb w2 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (h2 ▸ hv2 ▸ hve))).1)).elim
        · simp [hv3]
        · simp [hv4]) (by rw [card_pair hw34, hW12_2])
      have hnb34_eq : nb E x34 ∩ W = W.erase x34 := eq_of_subset_of_card_le
        (fun v hv => mem_erase.mpr ⟨fun e => not_self_nb x34 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ (mem_inter.mp hv).1))).1), (mem_inter.mp hv).2⟩)
        (by rw [card_erase_of_mem hx34W, hW4, hW34_3])
      by_cases hboth12 : w1 ∈ S6W ∧ w2 ∈ S6W
      · rcases (show x34 = w3 ∨ x34 = w4 by simpa using hx34_in) with hx3 | hx4
        · have he13 : ({w1, w3} : B) ∈ E := by
            have : w1 ∈ nb E w3 ∩ W := (hx3 ▸ hnb34_eq) ▸ mem_erase.mpr ⟨hw13, hw1W⟩
            rw [pair_comm]; exact mem_nb.mp (mem_inter.mp this).1
          exact x0_full_W_s6_kill_123 hL hM hx0_pd huniq hc hpos hcsz3 hA hmin hrx0 hfull
            hx0B0 hB0_eq hB0c hWeq hUeq hp1A hp2A
            hw12 hw13 hw14 hw23 hw24 hw34 hu01 hu02 hu12 hU3 hF3 hW4
            (mem_filter.mp hboth12.1).2 (mem_filter.mp hboth12.2).2 (hx3 ▸ hr34) he13
        · have he14 : ({w1, w4} : B) ∈ E := by
            have : w1 ∈ nb E w4 ∩ W := (hx4 ▸ hnb34_eq) ▸ mem_erase.mpr ⟨hw14, hw1W⟩
            rw [pair_comm]; exact mem_nb.mp (mem_inter.mp this).1
          have hW_sw : W = {w1, w2, w4, w3} := by rw [hWeq]; ext v; simp [or_comm, or_left_comm, or_assoc]
          have hU_sw : U = {u0, u2, u1} := by rw [hUeq]; ext i; simp [or_comm, or_left_comm, or_assoc]
          exact x0_full_W_s6_kill_123 hL hM hx0_pd huniq hc hpos hcsz3 hA hmin hrx0 hfull
            hx0B0 hB0_eq hB0c hW_sw hU_sw hp2A hp1A
            hw12 hw14 hw13 hw24 hw23 hw34.symm hu02 hu01 hu12.symm hU3 hF3 hW4
            (mem_filter.mp hboth12.1).2 (mem_filter.mp hboth12.2).2 (hx4 ▸ hr34) he14
      · have h34_both : w3 ∈ S6W ∧ w4 ∈ S6W := by
          have hsub : S6W ⊆ {x12, w3, w4} := fun v hv => by
            have hvW := hS6W_sub hv; rw [hWeq] at hvW
            rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with hv1 | hv2 | hv3 | hv4
            · rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2
              · simp [hv1, h1]
              · exact (hboth12 ⟨hv1 ▸ hv, h2 ▸ hx12S⟩).elim
            · rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2
              · exact (hboth12 ⟨h1 ▸ hx12S, hv2 ▸ hv⟩).elim
              · simp [hv2, h2]
            · simp [hv3]
            · simp [hv4]
          have hx12_3 : x12 ≠ w3 := by rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2; exact h1 ▸ hw13; exact h2 ▸ hw23
          have hx12_4 : x12 ≠ w4 := by rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2; exact h1 ▸ hw14; exact h2 ▸ hw24
          have heq : S6W = {x12, w3, w4} := eq_of_subset_of_card_le hsub
            (by rw [card_insert_of_notMem (by simp [hx12_3, hx12_4]), card_pair hw34]; omega)
          rw [heq]; simp
        have he_12_3 : ({x12, w3} : B) ∈ E := mem_nb.mp (mem_inter.mp (show w3 ∈ nb E x12 ∩ W by rw [hnb12_eq]; simp)).1
        have he_12_4 : ({x12, w4} : B) ∈ E := mem_nb.mp (mem_inter.mp (show w4 ∈ nb E x12 ∩ W by rw [hnb12_eq]; simp)).1
        have he_34 : ({w3, w4} : B) ∈ E := by
          rcases (show x34 = w3 ∨ x34 = w4 by simpa using hx34_in) with hx3 | hx4
          · exact mem_nb.mp (mem_inter.mp (show w4 ∈ nb E w3 ∩ W by rw [← hx3, hnb34_eq]; exact mem_erase.mpr ⟨hx3 ▸ hw34.symm, hw4W⟩)).1
          · rw [pair_comm]; exact mem_nb.mp (mem_inter.mp (show w3 ∈ nb E w4 ∩ W by rw [← hx4, hnb34_eq]; exact mem_erase.mpr ⟨hx4 ▸ hw34, hw3W⟩)).1
        exact s6_triangle_free hM hx0_pd huniq hc hA hmin (by omega)
          (by have := (mem_filter.mp h34_both.1).2; omega) (by have := (mem_filter.mp h34_both.2).2; omega) he_12_3 he_12_4 he_34
    by_cases hhit12 : a ∈ ({w1, w2} : B) ∨ b ∈ ({w1, w2} : B)
    · rcases hhit12 with h1 | h2
      · exact hcase_edge a b haS hbS h1 he_ab
      · exact hcase_edge b a hbS haS h2 (pair_comm a b ▸ he_ab)
    · push Not at hhit12
      have ha34 : a ∈ ({w3, w4} : B) := by
        have h := haW; rw [hWeq] at h
        rcases (show a = w1 ∨ a = w2 ∨ a = w3 ∨ a = w4 by simpa using h) with h1 | h2 | h3 | h4
        · exact (hhit12.1 (by simp [h1])).elim
        · exact (hhit12.1 (by simp [h2])).elim
        · simp [h3]
        · simp [h4]
      have hb34 : b ∈ ({w3, w4} : B) := by
        have h := hbW; rw [hWeq] at h
        rcases (show b = w1 ∨ b = w2 ∨ b = w3 ∨ b = w4 by simpa using h) with h1 | h2 | h3 | h4
        · exact (hhit12.2 (by simp [h1])).elim
        · exact (hhit12.2 (by simp [h2])).elim
        · simp [h3]
        · simp [h4]
      have he34 : ({w3, w4} : B) ∈ E := by
        rcases (show a = w3 ∨ a = w4 by simpa using ha34) with ha3 | ha4 <;>
        rcases (show b = w3 ∨ b = w4 by simpa using hb34) with hb3 | hb4
        · exact (hab_ne (ha3.trans hb3.symm)).elim
        · exact ha3 ▸ hb4 ▸ he_ab
        · exact pair_comm w4 w3 ▸ ha4 ▸ hb3 ▸ he_ab
        · exact (hab_ne (ha4.trans hb4.symm)).elim
      have hw3S : w3 ∈ S6W := by
        rcases (show a = w3 ∨ a = w4 by simpa using ha34) with ha3 | ha4; exact ha3 ▸ haS
        · rcases (show b = w3 ∨ b = w4 by simpa using hb34) with hb3 | hb4; exact hb3 ▸ hbS; exact (hab_ne (ha4.trans hb4.symm)).elim
      have hw4S : w4 ∈ S6W := by
        rcases (show a = w3 ∨ a = w4 by simpa using ha34) with ha3 | ha4
        · rcases (show b = w3 ∨ b = w4 by simpa using hb34) with hb3 | hb4; exact (hab_ne (ha3.trans hb3.symm)).elim; exact hb4 ▸ hbS
        · exact ha4 ▸ haS
      have hr3 := (mem_filter.mp hw3S).2; have hr4 := (mem_filter.mp hw4S).2
      obtain ⟨x12, hx12_er⟩ := card_pos.mp (show 0 < ((S6W.erase w3).erase w4).card by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hw34.symm, hw4S⟩), card_erase_of_mem hw3S]; omega)
      have hx12S := (mem_erase.mp (mem_erase.mp hx12_er).2).2
      have hx12W := hS6W_sub hx12S; have hr12 := (mem_filter.mp hx12S).2
      have hx12_3 := (mem_erase.mp (mem_erase.mp hx12_er).2).1
      have hx12_4 := (mem_erase.mp hx12_er).1
      have hx12_in : x12 ∈ ({w1, w2} : B) := by
        have h := hx12W; rw [hWeq] at h
        rcases (show x12 = w1 ∨ x12 = w2 ∨ x12 = w3 ∨ x12 = w4 by simpa using h) with h1 | h2 | h3 | h4
        · simp [h1]
        · simp [h2]
        · exact (hx12_3 h3).elim
        · exact (hx12_4 h4).elim
      by_cases h12_3 : ({x12, w3} : B) ∈ E
      · exact hcase_edge x12 w3 hx12S hw3S hx12_in h12_3
      · by_cases h12_4 : ({x12, w4} : B) ∈ E
        · exact hcase_edge x12 w4 hx12S hw4S hx12_in h12_4
        · have hnb12_W0 : (nb E x12 ∩ W).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
            obtain ⟨hve, hvW⟩ := mem_inter.mp hv; rw [hWeq] at hvW
            rcases (show v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hvW) with hv1 | hv2 | hv3 | hv4
            · rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2
              · exact not_self_nb w1 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (h1 ▸ hv1 ▸ hve))).1)
              · exact hw12_notE (pair_comm w2 w1 ▸ h2 ▸ hv1 ▸ mem_nb.mp hve)
            · rcases (show x12 = w1 ∨ x12 = w2 by simpa using hx12_in) with h1 | h2
              · exact hw12_notE (h1 ▸ hv2 ▸ mem_nb.mp hve)
              · exact not_self_nb w2 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (h2 ▸ hv2 ▸ hve))).1)
            · exact h12_3 (hv3 ▸ mem_nb.mp hve)
            · exact h12_4 (hv4 ▸ mem_nb.mp hve))
          have hY12_6 : (nb E x12 ∩ Y).card = 6 := by have := hnb_card_split x12 hx12W; omega
          have hdisj34 : Disjoint (nb E w3 ∩ Y) (nb E w4 ∩ Y) :=
            x0_full_disj_nbY_of_s6W_edge hM huniq hc hA hmin hF3 hfull hw3W hw4W hr3 hr4 he34
          have hY3_ge3 : 3 ≤ (nb E w3 ∩ Y).card := by have := hnb_card_split w3 hw3W; have := hnbW_le3 w3 hw3W; omega
          have hY4_ge3 : 3 ≤ (nb E w4 ∩ Y).card := by have := hnb_card_split w4 hw4W; have := hnbW_le3 w4 hw4W; omega
          have hU3_le := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 w3 (hWx0 w3 hw3W) hr3).2
          have hU4_le := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 w4 (hWx0 w4 hw4W) hr4).2
          have hun34 := no_add hA hmin he34
          have hdisj_u34 : Disjoint (used c A w3) (used c A w4) := by
            have h := card_union_add_card_inter (used c A w3) (used c A w4)
            rw [hun34, card_univ, Fintype.card_fin] at h
            exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
          by_cases hu0_3 : u0 ∈ used c A w3
          · exact x0_full_W_s6_kill_34 hL hM hx0_pd huniq hc hpos hA hmin hrx0 hfull
              hx0B0 hB0_eq hB0c (show _ = _ from hWeq) (show _ = _ from hUeq) hw12 hu01 hu02 hu12
              (show _ = 3 from hU3) (show _ = 3 from hF3) hx12_in hr12
              (show _ = 0 from hnb12_W0) (show _ = 6 from hY12_6)
              hp1A hp2A hu0_3 hdisj_u34 (show Disjoint _ _ from hdisj34)
              (show 3 ≤ _ from hY3_ge3) (show 3 ≤ _ from hY4_ge3)
          · have hu0_4 : u0 ∈ used c A w4 := (mem_union.mp (hun34 ▸ mem_univ u0)).resolve_left hu0_3
            have hW_sw : ((univ : B) \ insert x0 (nb (remaining M A) x0)) = {w1, w2, w4, w3} := by
              change W = _; rw [hWeq]; ext v; simp [or_comm, or_left_comm, or_assoc]
            have hU_sw : used c A x0 = {u0, u2, u1} := by
              change U = _; rw [hUeq]; ext i; simp [or_comm, or_left_comm, or_assoc]
            exact x0_full_W_s6_kill_34 hL hM hx0_pd huniq hc hpos hA hmin hrx0 hfull
              hx0B0 hB0_eq hB0c hW_sw hU_sw hw12 hu02 hu01 hu12.symm
              (show _ = 3 from hU3) (show _ = 3 from hF3) hx12_in hr12
              (show _ = 0 from hnb12_W0) (show _ = 6 from hY12_6)
              hp2A hp1A hu0_4 hdisj_u34.symm (show Disjoint _ _ from hdisj34.symm)
              (show 3 ≤ _ from hY4_ge3) (show 3 ≤ _ from hY3_ge3)
  · push Not at hex_edge
    exact x0_full_W_s6_kill_ind hL hM hx0_pd huniq hc hpos hcsz3 hA hmin hrx0 hfull hgt2 hex_edge

private def IsForestOn (E' : S) (Z : B) : Prop :=
  ∀ X ⊆ Z, X.Nonempty → ∃ v ∈ X, ((E'.filter fun e => v ∈ e).filter fun e => (e ∩ X).card = 2).card ≤ 1

private lemma deg_in_eq_nb_inter {E' : S} (h2 : ∀ e ∈ E', e.card = 2) {X : B} {v : V} (hvX : v ∈ X) :
    ((E'.filter fun e => v ∈ e).filter fun e => (e ∩ X).card = 2).card = (nb E' v ∩ X).card := by
  have heq : (E'.filter fun e => v ∈ e).filter (fun e => (e ∩ X).card = 2) =
      (nb E' v ∩ X).image (fun u => ({v, u} : B)) := by
    ext e; simp only [mem_filter, mem_image, mem_inter, mem_nb]
    constructor
    · rintro ⟨⟨heE, hve⟩, heX2⟩
      obtain ⟨u, huv, hpeq⟩ := ends (h2 e heE) hve
      have huX : u ∈ X := by
        have heq_sub : e ∩ X = e := eq_of_subset_of_card_le inter_subset_left (by rw [h2 e heE, heX2])
        exact (mem_inter.mp (heq_sub.symm ▸ (by simp [hpeq] : u ∈ e))).2
      exact ⟨u, ⟨hpeq ▸ heE, huX⟩, hpeq.symm⟩
    · rintro ⟨u, ⟨heE, huX⟩, rfl⟩
      refine ⟨⟨heE, by simp⟩, ?_⟩
      have hne : v ≠ u := fun h => by subst h; have := h2 _ heE; simp at this
      rw [inter_eq_left.mpr (fun w hw => by rcases (show w = v ∨ w = u by simpa using hw) with rfl | rfl <;> assumption),
        card_pair hne]
  rw [heq, card_image_of_injOn]
  intro a ha b hb hab
  dsimp only at hab
  have hae : ({v, a} : B) ∈ E' := mem_nb.mp (mem_inter.mp ha).1
  have hva : v ≠ a := fun h => by subst h; have := h2 _ hae; simp at this
  have : a ∈ ({v, b} : B) := hab ▸ by simp
  rcases (show a = v ∨ a = b by simpa using this) with h | h
  · exact (hva h.symm).elim
  · exact h

private lemma pair_mem_of_inter_card_two {a b : V} (hab : a ≠ b) {Z : B}
    (h : (({a, b} : B) ∩ Z).card = 2) : a ∈ Z ∧ b ∈ Z := by
  have heq : ({a, b} : B) ∩ Z = {a, b} := eq_of_subset_of_card_le inter_subset_left (by rw [card_pair hab, h])
  exact ⟨(mem_inter.mp (heq.symm ▸ (by simp : a ∈ ({a, b} : B)))).2,
         (mem_inter.mp (heq.symm ▸ (by simp : b ∈ ({a, b} : B)))).2⟩

private lemma forest_of_star {E' : S} (h2 : ∀ e ∈ E', e.card = 2) {Z : B} {c : V}
    (hstar : ∀ e ∈ E', (e ∩ Z).card = 2 → c ∈ e) : IsForestOn E' Z := by
  intro X hXZ hne
  by_cases hex : ∃ v ∈ X, v ≠ c
  · obtain ⟨v, hvX, hvc⟩ := hex
    refine ⟨v, hvX, ?_⟩
    rw [deg_in_eq_nb_inter h2 hvX]
    have hsub : nb E' v ∩ X ⊆ ({c} : B) := fun u hu => by
      have heE := mem_nb.mp (mem_inter.mp hu).1
      have huX := (mem_inter.mp hu).2
      have hvu : v ≠ u := fun h => by subst h; have := h2 _ heE; simp at this
      have hcard2 : (({v, u} : B) ∩ Z).card = 2 := by
        rw [inter_eq_left.mpr (fun w hw => by rcases (show w = v ∨ w = u by simpa using hw) with rfl | rfl; exact hXZ hvX; exact hXZ huX),
          card_pair hvu]
      have hc_in := hstar _ heE hcard2
      rcases (show c = v ∨ c = u by simpa using hc_in) with h | h
      · exact (hvc h.symm).elim
      · exact mem_singleton.mpr h.symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    obtain ⟨v, hvX⟩ := hne
    refine ⟨v, hvX, ?_⟩
    rw [deg_in_eq_nb_inter h2 hvX]
    have hempty : nb E' v ∩ X = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
      have heE := mem_nb.mp (mem_inter.mp hu).1
      have hvc := hex v hvX; have huc := hex u (mem_inter.mp hu).2
      have h := h2 _ heE; rw [hvc, huc] at h; simp at h
    rw [hempty]; simp

private lemma forest_insert_deg_le1 {E' : S} (h2 : ∀ e ∈ E', e.card = 2) {Z : B} {a : V}
    (hZ : IsForestOn E' Z) (hdeg : (nb E' a ∩ Z).card ≤ 1) : IsForestOn E' (insert a Z) := by
  intro X hX hne
  by_cases haX : a ∈ X
  · refine ⟨a, haX, ?_⟩
    rw [deg_in_eq_nb_inter h2 haX]
    have hsub : nb E' a ∩ X ⊆ nb E' a ∩ Z := fun u hu => by
      have heE := mem_nb.mp (mem_inter.mp hu).1
      have hau : u ≠ a := fun h => by subst h; have := h2 _ heE; simp at this
      exact mem_inter.mpr ⟨(mem_inter.mp hu).1, (mem_insert.mp (hX (mem_inter.mp hu).2)).resolve_left hau⟩
    exact (card_le_card hsub).trans hdeg
  · exact hZ X (fun v hv => (mem_insert.mp (hX hv)).resolve_left (fun e => haX (e ▸ hv))) hne

private lemma forest_of_bipartite_deg_le1 {E' : S} (h2 : ∀ e ∈ E', e.card = 2) {A_set B_set : B}
    (hA : IsForestOn E' A_set)
    (hBind : ∀ u ∈ B_set, ∀ v ∈ B_set, ({u, v} : B) ∉ E')
    (hBdeg : ∀ u ∈ B_set, (nb E' u ∩ A_set).card ≤ 1) : IsForestOn E' (A_set ∪ B_set) := by
  intro X hX hne
  by_cases hex : ∃ u ∈ X, u ∈ B_set
  · obtain ⟨u, huX, huB⟩ := hex
    refine ⟨u, huX, ?_⟩
    rw [deg_in_eq_nb_inter h2 huX]
    have hsub : nb E' u ∩ X ⊆ nb E' u ∩ A_set := fun v hv => by
      have heE := mem_nb.mp (mem_inter.mp hv).1
      rcases mem_union.mp (hX (mem_inter.mp hv).2) with hvA | hvB
      · exact mem_inter.mpr ⟨(mem_inter.mp hv).1, hvA⟩
      · exact (hBind u huB v hvB heE).elim
    exact (card_le_card hsub).trans (hBdeg u huB)
  · push Not at hex
    exact hA X (fun v hv => (mem_union.mp (hX hv)).resolve_right (hex v hv)) hne

private def IsMatchIn (E : S) (R : B) (M6 : S) : Prop :=
  M6 ⊆ E ∧ (∀ e ∈ M6, e ⊆ R) ∧ (∀ e ∈ M6, ∀ f ∈ M6, e ≠ f → Disjoint e f)

private def IsMaxMatchIn (E : S) (R : B) (M6 : S) : Prop :=
  IsMatchIn E R M6 ∧ ∀ e ∈ E, e ⊆ R → ¬ Disjoint e (M6.biUnion id)

private lemma extend_maximal_matching (E : S) (h2 : ∀ e ∈ E, e.card = 2) (R : B) (M0 : S)
    (hM0 : IsMatchIn E R M0) :
    ∃ M6 : S, M0 ⊆ M6 ∧ IsMaxMatchIn E R M6 := by
  classical
  let Cand := E.powerset.filter fun M6 => M0 ⊆ M6 ∧ IsMatchIn E R M6
  have hne : Cand.Nonempty := ⟨M0, mem_filter.mpr ⟨mem_powerset.mpr hM0.1, Subset.refl _, hM0⟩⟩
  obtain ⟨M6, hM6C, hmax⟩ := exists_max_image Cand Finset.card hne
  obtain ⟨hM0sub, hM6⟩ := (mem_filter.mp hM6C).2
  refine ⟨M6, hM0sub, hM6, fun e heE heR hdisj => ?_⟩
  have he_not : e ∉ M6 := fun h => by
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [h2 e heE]; omega)
    exact disjoint_left.mp hdisj hv (mem_biUnion.mpr ⟨e, h, hv⟩)
  have hM6' : IsMatchIn E R (insert e M6) := by
    refine ⟨insert_subset heE hM6.1, fun f hf => ?_, fun f hf g hg hfg => ?_⟩
    · rcases mem_insert.mp hf with rfl | hfM; exact heR; exact hM6.2.1 f hfM
    · rcases mem_insert.mp hf with rfl | hfM <;> rcases mem_insert.mp hg with rfl | hgM
      · exact (hfg rfl).elim
      · exact disjoint_left.mpr fun v hvf hvg => disjoint_left.mp hdisj hvf (mem_biUnion.mpr ⟨g, hgM, hvg⟩)
      · exact (disjoint_left.mpr fun v hvg hvf => disjoint_left.mp hdisj hvg (mem_biUnion.mpr ⟨f, hfM, hvf⟩)).symm
      · exact hM6.2.2 f hfM g hgM hfg
  have hC' : insert e M6 ∈ Cand := mem_filter.mpr ⟨mem_powerset.mpr hM6'.1, hM0sub.trans (subset_insert e M6), hM6'⟩
  have hle := hmax (insert e M6) hC'
  rw [card_insert_of_notMem he_not] at hle; omega

set_option maxHeartbeats 600000 in
private lemma x0_full_close_of_good {L M : S} (hM : QuadCore L M)
    {x0 : V} {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hrx0 : rdeg M A x0 = 7)
    (hle6 : ∀ v, v ≠ x0 → rdeg M A v ≤ 6)
    (hF3 : ((univ : Finset I) \ used c A x0).card = 3)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i)
    {i0 : I} (hi0F : i0 ∈ (univ : Finset I) \ used c A x0)
    {T : ↑(Triples M)} (hT_blk : T ∈ cblk c i0) (hTY : T.1 ⊆ nb (remaining M A) x0)
    {y1 y2 : V} (hy1T : y1 ∈ T.1) (hy2Y : y2 ∈ nb (remaining M A) x0 \ T.1)
    {M6 : S}
    (hM6 : IsMatchIn (remaining M A)
      (((univ : B) \ insert x0 (nb (remaining M A) x0)) ∪ ((nb (remaining M A) x0 \ T.1).erase y2)) M6)
    (hS6_cov : (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => rdeg M A w = 6) ⊆ M6.biUnion id)
    (hY_le1 : (((nb (remaining M A) x0).filter fun y => rdeg M A y = 5) \ ({y1, y2} ∪ M6.biUnion id)).card ≤ 1)
    (hforZ : IsForestOn (remaining M A \ insert ({x0, y1} : B) (insert ({x0, y2} : B) M6))
      ((((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => rdeg M A w = 6) ∪
        (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => rdeg M A w = 5) \ M6.biUnion id)) ∪
        (((nb (remaining M A) x0).filter (fun y => rdeg M A y = 5)) \ ({y1, y2} ∪ M6.biUnion id)))) : False := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let F := (univ : Finset I) \ used c A x0
  let R6 := W ∪ ((Y \ T.1).erase y2)
  let S6W := W.filter fun w => rdeg M A w = 6
  let S5W := W.filter fun w => rdeg M A w = 5
  let Y5 := Y.filter fun y => rdeg M A y = 5
  let YX := Y5 \ ({y1, y2} ∪ M6.biUnion id)
  let Z := (S6W ∪ (S5W \ M6.biUnion id)) ∪ YX
  let E' := E \ insert ({x0, y1} : B) (insert ({x0, y2} : B) M6)
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hE'2 : ∀ e ∈ E', e.card = 2 := fun e he => hrem2 e (mem_sdiff.mp he).1
  have hTc : c T = i0 := (mem_filter.mp hT_blk).2
  have hy1Y : y1 ∈ Y := hTY hy1T
  have hy2Y' : y2 ∈ Y := (mem_sdiff.mp hy2Y).1
  have hy2_notT : y2 ∉ T.1 := (mem_sdiff.mp hy2Y).2
  have hy12 : y1 ≠ y2 := fun e => hy2_notT (e ▸ hy1T)
  have he1E : ({x0, y1} : B) ∈ E := mem_nb.mp hy1Y
  have he2E : ({x0, y2} : B) ∈ E := mem_nb.mp hy2Y'
  have hx0_y1 : x0 ≠ y1 := mem_pair_ne (mem_sdiff.mp he1E).1
  have hx0_y2 : x0 ≠ y2 := mem_pair_ne (mem_sdiff.mp he2E).1
  have he12_ne : ({x0, y1} : B) ≠ ({x0, y2} : B) := fun e => by
    have : y1 ∈ ({x0, y2} : B) := e ▸ by simp
    rcases (show y1 = x0 ∨ y1 = y2 by simpa using this) with h | h; exact hx0_y1 h.symm; exact hy12 h
  have hx0_notR6 : x0 ∉ R6 := fun h => by
    rcases mem_union.mp h with hW | hY
    · exact (mem_sdiff.mp hW).2 (mem_insert_self _ _)
    · exact not_self_nb x0 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_sdiff.mp (mem_erase.mp hY).2).1)).1)
  have hy2_notR6 : y2 ∉ R6 := fun h => by
    rcases mem_union.mp h with hW | hY
    · exact (mem_sdiff.mp hW).2 (mem_insert_of_mem hy2Y')
    · exact (mem_erase.mp hY).1 rfl
  have hT_disj_R6 : Disjoint T.1 R6 := disjoint_left.mpr fun v hvT hvR => by
    rcases mem_union.mp hvR with hW | hY
    · exact (mem_sdiff.mp hW).2 (mem_insert_of_mem (hTY hvT))
    · exact (mem_sdiff.mp (mem_erase.mp hY).2).2 hvT
  have hx0_notT : x0 ∉ T.1 := fun h => not_self_nb x0 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hTY h))).1)
  -- Build k = 7 coloring (c7, P7)
  let c7 : Paint M 7 := fun B => if B = T then (6 : Fin 7) else (c B).castSucc
  let P7 : Fin 7 → S := fun i =>
    if h : i.val < 6 then
      let j : I := ⟨i.val, h⟩
      if j = i0 then insert ({x0, y1} : B) (classes A j) else classes A j
    else insert ({x0, y2} : B) M6
  have hP7_6 : P7 (6 : Fin 7) = insert ({x0, y2} : B) M6 := by simp [P7]
  have hP7_cast : ∀ j : I, P7 j.castSucc = if j = i0 then insert ({x0, y1} : B) (classes A j) else classes A j := by
    intro j; simp [P7, j.isLt]
  have hc7 : Proper c7 := by
    intro a b hab hmeet heq
    dsimp only [c7] at heq
    split_ifs at heq with ha hb hb
    · exact hab (ha.trans hb.symm)
    · have := congrArg Fin.val heq; simp at this; exact absurd this (by omega)
    · have := congrArg Fin.val heq; simp at this; exact absurd this (by omega)
    · exact hc a b hab hmeet (Fin.castSucc_injective _ heq)
  have hP7_pairs : ∀ i : Fin 7, ∀ e ∈ P7 i, e ∈ Pairs M := by
    intro i e he
    by_cases hi : i.val < 6
    · have hi_eq : i = (⟨i.val, hi⟩ : I).castSucc := Fin.ext rfl
      rw [hi_eq, hP7_cast] at he
      split_ifs at he with hj
      · rcases mem_insert.mp he with rfl | hec
        · exact (mem_sdiff.mp he1E).1
        · exact (hA.1 _ (class_mem.mp hec)).1
      · exact (hA.1 _ (class_mem.mp he)).1
    · have hi6 : i = (6 : Fin 7) := Fin.ext (by omega)
      rw [hi6, hP7_6] at he
      rcases mem_insert.mp he with rfl | heM
      · exact (mem_sdiff.mp he2E).1
      · exact (mem_sdiff.mp (hM6.1 heM)).1
  have hP7_disj : ∀ i : Fin 7, ∀ e ∈ P7 i, ∀ f ∈ P7 i, e ≠ f → Disjoint e f := by
    intro i e he f hf hef
    by_cases hi : i.val < 6
    · have hi_eq : i = (⟨i.val, hi⟩ : I).castSucc := Fin.ext rfl
      rw [hi_eq, hP7_cast] at he hf
      split_ifs at he hf with hj
      · have h1_disj : ∀ g ∈ classes A i0, Disjoint ({x0, y1} : B) g := fun g hg => by
          have hgA := class_mem.mp hg
          refine disjoint_left.mpr fun v hv1 hvg => ?_
          rcases (show v = x0 ∨ v = y1 by simpa using hv1) with rfl | rfl
          · exact (mem_sdiff.mp hi0F).2 (mem_union_right _ (mem_pc.mpr ⟨(g, i0), hgA, hvg, rfl⟩))
          · exact disjoint_left.mp ((hA.1 _ hgA).2 T hTc) hy1T hvg
        rcases mem_insert.mp he with rfl | hec <;> rcases mem_insert.mp hf with rfl | hfc
        · exact (hef rfl).elim
        · exact h1_disj f (hj ▸ hfc)
        · exact (h1_disj e (hj ▸ hec)).symm
        · exact (hA.2 _ (class_mem.mp hec) _ (class_mem.mp hfc) (fun eq => hef (congrArg Prod.fst eq))).2 rfl
      · exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf) (fun eq => hef (congrArg Prod.fst eq))).2 rfl
    · have hi6 : i = (6 : Fin 7) := Fin.ext (by omega)
      rw [hi6, hP7_6] at he hf
      have h2_disj : ∀ g ∈ M6, Disjoint ({x0, y2} : B) g := fun g hg =>
        disjoint_left.mpr fun v hv2 hvg => by
          rcases (show v = x0 ∨ v = y2 by simpa using hv2) with rfl | rfl
          · exact hx0_notR6 (hM6.2.1 g hg hvg)
          · exact hy2_notR6 (hM6.2.1 g hg hvg)
      rcases mem_insert.mp he with rfl | heM <;> rcases mem_insert.mp hf with rfl | hfM
      · exact (hef rfl).elim
      · exact h2_disj f hfM
      · exact (h2_disj e heM).symm
      · exact hM6.2.2 e heM f hfM hef
  have hP7_blk : ∀ B : ↑(Triples M), ∀ e ∈ P7 (c7 B), Disjoint B.1 e := by
    intro B e he
    dsimp only [c7] at he
    split_ifs at he with hBT
    · rw [hP7_6] at he; rw [hBT]
      rcases mem_insert.mp he with rfl | heM
      · exact disjoint_left.mpr fun v hvT hv2 => by
          rcases (show v = x0 ∨ v = y2 by simpa using hv2) with rfl | rfl
          · exact hx0_notT hvT
          · exact hy2_notT hvT
      · exact disjoint_left.mpr fun v hvT hve => disjoint_left.mp hT_disj_R6 hvT (hM6.2.1 e heM hve)
    · rw [hP7_cast] at he
      split_ifs at he with hci0
      · rcases mem_insert.mp he with rfl | hec
        · exact disjoint_left.mpr fun v hvB hv1 => by
            rcases (show v = x0 ∨ v = y1 by simpa using hv1) with hv' | hv'
            · exact (mem_sdiff.mp hi0F).2 (mem_union_left _ (mem_tc.mpr ⟨B, hv' ▸ hvB, hci0⟩))
            · exact hc B T hBT ⟨y1, mem_inter.mpr ⟨hv' ▸ hvB, hy1T⟩⟩ (hci0.trans hTc.symm)
        · exact (hA.1 _ (class_mem.mp hec)).2 B rfl
      · exact (hA.1 _ (class_mem.mp he)).2 B rfl
  have hun_P7 : univ.biUnion P7 = A.image Prod.fst ∪ insert ({x0, y1} : B) (insert ({x0, y2} : B) M6) := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, mem_image, mem_insert]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < 6
      · have hi_eq : i = (⟨i.val, hlt⟩ : I).castSucc := Fin.ext rfl
        rw [hi_eq, hP7_cast] at hi
        split_ifs at hi with hj
        · rcases mem_insert.mp hi with rfl | hec
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨(e, ⟨i.val, hlt⟩), class_mem.mp hec, rfl⟩
        · exact Or.inl ⟨(e, ⟨i.val, hlt⟩), class_mem.mp hi, rfl⟩
      · have hi6 : i = (6 : Fin 7) := Fin.ext (by omega)
        rw [hi6, hP7_6] at hi
        rcases mem_insert.mp hi with rfl | heM
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr heM))
    · rintro (⟨⟨e', j⟩, hpA, rfl⟩ | rfl | rfl | heM)
      · refine ⟨j.castSucc, ?_⟩
        rw [hP7_cast]; split_ifs
        · exact mem_insert_of_mem (class_mem.mpr hpA)
        · exact class_mem.mpr hpA
      · refine ⟨i0.castSucc, ?_⟩; rw [hP7_cast]; simp
      · refine ⟨(6 : Fin 7), ?_⟩; rw [hP7_6]; simp
      · refine ⟨(6 : Fin 7), ?_⟩; rw [hP7_6]; exact mem_insert_of_mem heM
  have hrem_eq : ∀ v : V,
      (M.filter (fun e : Block => e.card = 2 ∧ v ∈ e)) \ univ.biUnion P7 = E'.filter fun e => v ∈ e := by
    intro v; ext e; simp only [mem_sdiff, mem_filter, hun_P7, mem_union, E', remaining, Pairs, E]
    tauto
  have hdeg_le : ∀ v : V, PairDegree E' v ≤ rdeg M A v := fun v =>
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hdeg_drop : ∀ v : V, ∀ e ∈ insert ({x0, y1} : B) (insert ({x0, y2} : B) M6), e ∈ E → v ∈ e →
      PairDegree E' v + 1 ≤ rdeg M A v := by
    intro v e he_in heE hve
    have hsub : insert e (E'.filter fun f => v ∈ f) ⊆ E.filter fun f => v ∈ f :=
      insert_subset (mem_filter.mpr ⟨heE, hve⟩) (filter_subset_filter _ sdiff_subset)
    have hnot : e ∉ E'.filter fun f => v ∈ f := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 he_in
    have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle; exact hle
  have hdeg_x0 : PairDegree E' x0 = 5 := by
    have hsub : E'.filter (fun e => x0 ∈ e) = ((E.filter fun e => x0 ∈ e).erase ({x0, y1} : B)).erase ({x0, y2} : B) := by
      ext e; simp only [mem_filter, mem_erase, E', mem_sdiff, mem_insert]
      constructor
      · rintro ⟨⟨heE, hnot⟩, hx0e⟩
        push Not at hnot
        exact ⟨hnot.2.1, hnot.1, heE, hx0e⟩
      · rintro ⟨hne2, hne1, heE, hx0e⟩
        refine ⟨⟨heE, ?_⟩, hx0e⟩
        rintro (rfl | rfl | heM)
        · exact hne1 rfl
        · exact hne2 rfl
        · exact hx0_notR6 (hM6.2.1 e heM hx0e)
    change (E'.filter fun e => x0 ∈ e).card = 5
    rw [hsub, card_erase_of_mem (mem_erase.mpr ⟨he12_ne.symm, mem_filter.mpr ⟨he2E, by simp⟩⟩),
      card_erase_of_mem (mem_filter.mpr ⟨he1E, by simp⟩)]
    change rdeg M A x0 - 1 - 1 = 5; omega
  have hY_rdeg_le5 : ∀ y ∈ Y, rdeg M A y ≤ 5 := fun y hy => by
    have hFsub : F ⊆ tc c y := fun j hj => mem_cover_iff.mp (hfull j hj hy)
    have htd3 : 3 ≤ td M y := by rw [← tc_card hc y]; exact hF3 ▸ card_le_card hFsub
    have hdb := d_bound hM y; have hsp := residual_split hA y; omega
  have hdeg_le5 : ∀ v : V, PairDegree E' v ≤ 5 := by
    intro v
    by_cases hvx0 : v = x0; rw [hvx0, hdeg_x0]
    by_cases hvY : v ∈ Y
    · exact (hdeg_le v).trans (hY_rdeg_le5 v hvY)
    · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
      have hrv6 := hle6 v hvx0
      by_cases hr6 : rdeg M A v = 6
      · obtain ⟨e, heM6, hve⟩ := mem_biUnion.mp (hS6_cov (mem_filter.mpr ⟨hvW, hr6⟩))
        have := hdeg_drop v e (mem_insert_of_mem (mem_insert_of_mem heM6)) (hM6.1 heM6) hve; omega
      · have := hdeg_le v; omega
  have hX5_sub : (univ.filter fun v => PairDegree E' v = 5) ⊆ insert x0 Z := by
    intro v hv
    have hv5 : PairDegree E' v = 5 := (mem_filter.mp hv).2
    by_cases hvx0 : v = x0; exact hvx0 ▸ mem_insert_self _ _
    refine mem_insert_of_mem ?_
    by_cases hvY : v ∈ Y
    · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvY, by have := hdeg_le v; have := hY_rdeg_le5 v hvY; omega⟩, ?_⟩)
      intro hbad
      rcases mem_union.mp hbad with h12 | hM
      · rcases (show v = y1 ∨ v = y2 by simpa using h12) with hv1 | hv2
        · rw [hv1] at hv5; have := hdeg_drop y1 {x0, y1} (mem_insert_self _ _) he1E (by simp); have := hY_rdeg_le5 y1 hy1Y; omega
        · rw [hv2] at hv5; have := hdeg_drop y2 {x0, y2} (mem_insert_of_mem (mem_insert_self _ _)) he2E (by simp); have := hY_rdeg_le5 y2 hy2Y'; omega
      · obtain ⟨e, heM6, hve⟩ := mem_biUnion.mp hM
        have := hdeg_drop v e (mem_insert_of_mem (mem_insert_of_mem heM6)) (hM6.1 heM6) hve
        have := hY_rdeg_le5 v hvY; omega
    · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
      refine mem_union_left _ ?_
      have hrv6 := hle6 v hvx0; have hle := hdeg_le v
      by_cases hr6 : rdeg M A v = 6
      · exact mem_union_left _ (mem_filter.mpr ⟨hvW, hr6⟩)
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvW, by omega⟩, fun hM => ?_⟩)
        obtain ⟨e, heM6, hve⟩ := mem_biUnion.mp hM
        have := hdeg_drop v e (mem_insert_of_mem (mem_insert_of_mem heM6)) (hM6.1 heM6) hve; omega
  have hfor_ins : IsForestOn E' (insert x0 Z) := by
    refine forest_insert_deg_le1 hE'2 hforZ ?_
    have hsub : nb E' x0 ∩ Z ⊆ YX := fun v hv => by
      have hvE' := mem_nb.mp (mem_inter.mp hv).1
      have hvY : v ∈ Y := mem_nb.mpr (mem_sdiff.mp hvE').1
      rcases mem_union.mp (mem_inter.mp hv).2 with hW | hYX
      · exfalso
        have hvW : v ∈ W := by
          rcases mem_union.mp hW with h6 | h5
          · exact (mem_filter.mp h6).1
          · exact (mem_filter.mp (mem_sdiff.mp h5).1).1
        exact (mem_sdiff.mp hvW).2 (mem_insert_of_mem hvY)
      · exact hYX
    exact (card_le_card hsub).trans hY_le1
  apply QuadCore.noAbsorption hM
  refine ⟨7, by decide, c7, P7, hc7, hP7_pairs, hP7_disj, hP7_blk, ?_, ?_⟩
  · intro v; rw [hrem_eq]; have := hdeg_le5 v; change 7 + PairDegree E' v ≤ 12; omega
  · intro X hX hne
    have hX_sub : X ⊆ insert x0 Z := fun v hv => by
      have h := (mem_filter.mp (hX hv)).2; rw [hrem_eq] at h
      change 7 + PairDegree E' v = 12 at h
      exact hX5_sub (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    obtain ⟨v, hvX, hdeg1⟩ := hfor_ins X hX_sub hne
    refine ⟨v, hvX, ?_⟩
    have heq_f : ((M.filter fun b => b.card = 2) \ univ.biUnion P7).filter (fun e => v ∈ e ∧ e ⊆ X) =
        (E'.filter fun e => v ∈ e).filter fun e => (e ∩ X).card = 2 := by
      ext e; simp only [mem_filter, mem_sdiff, E', remaining, Pairs, E, hun_P7, mem_union]
      constructor
      · rintro ⟨⟨⟨heM, he2⟩, hnot⟩, hve, heX⟩
        refine ⟨⟨⟨⟨⟨heM, he2⟩, fun h => hnot (Or.inl h)⟩, fun h => hnot (Or.inr h)⟩, hve⟩, ?_⟩
        rw [inter_eq_left.mpr heX, he2]
      · rintro ⟨⟨⟨⟨⟨heM, he2⟩, hnot1⟩, hnot2⟩, hve⟩, heX2⟩
        refine ⟨⟨⟨heM, he2⟩, fun h => h.elim hnot1 hnot2⟩, hve, ?_⟩
        have hsub : e ∩ X = e := eq_of_subset_of_card_le inter_subset_left (by rw [he2, heX2])
        exact hsub ▸ inter_subset_right
    rw [heq_f]; exact hdeg1

set_option maxHeartbeats 1000000 in
private lemma x0_full_absorb_case2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle6 : ∀ v, v ≠ x0 → rdeg M A v ≤ 6)
    (hrx0 : rdeg M A x0 = 7)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i)
    (hS2 : (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => rdeg M A w = 6).card = 2) : False := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let U := used c A x0
  let F := (univ : Finset I) \ U
  let S6W := W.filter fun w => rdeg M A w = 6
  let S5W := W.filter fun w => rdeg M A w = 5
  let Y5 := Y.filter fun y => rdeg M A y = 5
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  obtain ⟨B0, w1, w2, w3, w4, c0, c1, c2, hx0B0, hB0_eq, hB0c, hp1A, hp2A,
    hWeq, hUeq, hw12, hw13, hw14, hw23, hw24, hw34, hu01, hu02, hu12, hU3, hF3, hW4⟩ :=
    x0_full_W_decomp hL hM hx0_pd hc hpos hcsz3 hA hrx0 hfull
  change W = {w1, w2, w3, w4} at hWeq; change U = {c0, c1, c2} at hUeq
  change U.card = 3 at hU3; change F.card = 3 at hF3; change W.card = 4 at hW4
  have hFcsz3 := x0_full_F_csz3 hL hM hc hcsz3 hA hrx0 (by change 2 ≤ F.card; omega) hfull
  obtain ⟨i0, hi0F, T, hT_blk, hTY, hT3⟩ := x0_full_exists_T_in_Y hL hM hc hpos hA hrx0 hF3 hfull hFcsz3
  have hY5_le2 : Y5.card ≤ 2 := x0_full_Y_s5_le2 hL hM hx0_pd hc hpos hcsz3 hA hmin hrx0 hfull
  have hS6W_le2 : S6W.card ≤ 2 := x0_full_W_s6_le2 hL hM hx0_pd huniq hc hpos hcsz3 hA hmin hrx0 hfull
  have hWx0 : ∀ w ∈ W, w ≠ x0 := fun w hw e => (mem_sdiff.mp hw).2 (e ▸ mem_insert_self _ _)
  have hWY : ∀ w ∈ W, w ∉ Y := fun w hw hY => (mem_sdiff.mp hw).2 (mem_insert_of_mem hY)
  have hYT4 : (Y \ T.1).card = 4 := by rw [card_sdiff_of_subset hTY, hY7, hT3]
  have hW_hits_U : ∀ w ∈ W, (used c A w ∩ U).Nonempty := fun w hw => by
    rw [hWeq] at hw
    rcases (show w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4 by simpa using hw) with hw' | hw' | hw' | hw'
    · rw [hw']; exact ⟨c0, mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, by simp [hB0_eq], hB0c⟩), by rw [hUeq]; simp⟩⟩
    · rw [hw']; exact ⟨c0, mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, by simp [hB0_eq], hB0c⟩), by rw [hUeq]; simp⟩⟩
    · rw [hw']; exact ⟨c1, mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨({x0, w3}, c1), hp1A, by simp, rfl⟩), by rw [hUeq]; simp⟩⟩
    · rw [hw']; exact ⟨c2, mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨({x0, w4}, c2), hp2A, by simp, rfl⟩), by rw [hUeq]; simp⟩⟩
  have hY5_used_F : ∀ y ∈ Y5, used c A y = F := fun y hy =>
    (x0_full_Y_s5_info hM hc hA hF3 hfull (mem_filter.mp hy).1 (mem_filter.mp hy).2).1
  have hU_sub_of_Y5 : ∀ w ∈ W, ∀ y ∈ Y5, ({w, y} : B) ∈ E → U ⊆ used c A w := fun w _ y hy he u hu => by
    have hun := no_add hA hmin he
    have huF : u ∉ used c A y := by rw [hY5_used_F y hy]; exact fun h => (mem_sdiff.mp h).2 hu
    exact (mem_union.mp (hun ▸ mem_univ u)).resolve_right huF
  have hno_s6_edge_ys : ∀ wa ∈ S6W, ∀ wb ∈ S6W, ∀ y ∈ Y5, ({wa, wb} : B) ∈ E → ({wa, y} : B) ∉ E := by
    intro wa hwa wb hwb y hy hab hay
    have hUsub := hU_sub_of_Y5 wa (mem_filter.mp hwa).1 y hy hay
    have hUa3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wa (hWx0 wa (mem_filter.mp hwa).1) (mem_filter.mp hwa).2).2
    have hUb3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wb (hWx0 wb (mem_filter.mp hwb).1) (mem_filter.mp hwb).2).2
    have hUa_eq : used c A wa = U := (eq_of_subset_of_card_le hUsub (by omega)).symm
    have hFsub : F ⊆ used c A wb := fun j hj =>
      (mem_union.mp (no_add hA hmin hab ▸ mem_univ j)).resolve_left (by rw [hUa_eq]; exact (mem_sdiff.mp hj).2)
    have hUb_eq : used c A wb = F := (eq_of_subset_of_card_le hFsub (by omega)).symm
    obtain ⟨u, hu⟩ := hW_hits_U wb (mem_filter.mp hwb).1
    rw [hUb_eq] at hu; exact (mem_sdiff.mp (mem_inter.mp hu).1).2 (mem_inter.mp hu).2
  have hno_tri_s6_s5_ys : ∀ wa ∈ S6W, ∀ u ∈ S5W, ∀ y ∈ Y5,
      ({wa, y} : B) ∈ E → ({wa, u} : B) ∈ E → ({u, y} : B) ∉ E := by
    intro wa hwa u hu y hy hay hau huy
    have hUsub_a := hU_sub_of_Y5 wa (mem_filter.mp hwa).1 y hy hay
    have hUsub_u := hU_sub_of_Y5 u (mem_filter.mp hu).1 y hy huy
    have hUa3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wa (hWx0 wa (mem_filter.mp hwa).1) (mem_filter.mp hwa).2).2
    have hUu4 := (x0_full_used_le_of_rdeg hM huniq hc hA).2 u (hWx0 u (mem_filter.mp hu).1) (mem_filter.mp hu).2
    have hUa_eq : used c A wa = U := (eq_of_subset_of_card_le hUsub_a (by omega)).symm
    have hFsub_u : F ⊆ used c A u := fun j hj =>
      (mem_union.mp (no_add hA hmin hau ▸ mem_univ j)).resolve_left (by rw [hUa_eq]; exact (mem_sdiff.mp hj).2)
    have huniv : univ ⊆ used c A u := fun j _ => by
      by_cases hjU : j ∈ U; exact hUsub_u hjU; exact hFsub_u (mem_sdiff.mpr ⟨mem_univ _, hjU⟩)
    have := card_le_card huniv; rw [card_univ, Fintype.card_fin] at this; omega
  have hno_s5_both_s6_edge : ∀ wa ∈ S6W, ∀ wb ∈ S6W, ∀ u ∈ S5W,
      ({wa, wb} : B) ∈ E → ({wa, u} : B) ∈ E → ({wb, u} : B) ∉ E := by
    intro wa hwa wb hwb u hu hab hau hbu
    have hUa3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wa (hWx0 wa (mem_filter.mp hwa).1) (mem_filter.mp hwa).2).2
    have hUb3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wb (hWx0 wb (mem_filter.mp hwb).1) (mem_filter.mp hwb).2).2
    have hUu4 := (x0_full_used_le_of_rdeg hM huniq hc hA).2 u (hWx0 u (mem_filter.mp hu).1) (mem_filter.mp hu).2
    have hun_ab := no_add hA hmin hab
    have hdisj : Disjoint (used c A wa) (used c A wb) := by
      have h := card_union_add_card_inter (used c A wa) (used c A wb)
      rw [hun_ab, card_univ, Fintype.card_fin] at h
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have huniv : univ ⊆ used c A u := fun j _ => by
      by_cases hja : j ∈ used c A wa
      · exact (mem_union.mp (no_add hA hmin hbu ▸ mem_univ j)).resolve_left (disjoint_left.mp hdisj hja)
      · exact (mem_union.mp (no_add hA hmin hau ▸ mem_univ j)).resolve_left hja
    have := card_le_card huniv; rw [card_univ, Fintype.card_fin] at this; omega
  -- Helper: pick y1 ∈ T.1 preferring T.1 ∩ Y5
  have hpick_y1 : ∃ y1 ∈ T.1, (T.1 ∩ Y5).Nonempty → y1 ∈ Y5 := by
    by_cases hne : (T.1 ∩ Y5).Nonempty
    · obtain ⟨y1, hy1⟩ := hne; exact ⟨y1, (mem_inter.mp hy1).1, fun _ => (mem_inter.mp hy1).2⟩
    · obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < T.1.card)
      exact ⟨y1, hy1, fun h => (hne h).elim⟩
  obtain ⟨y1, hy1T, hy1_pref⟩ := hpick_y1
  have hpick_y2_pref : ∃ y2 ∈ Y \ T.1, ((Y \ T.1) ∩ Y5).Nonempty → y2 ∈ Y5 := by
    by_cases hne : ((Y \ T.1) ∩ Y5).Nonempty
    · obtain ⟨y2, hy2⟩ := hne; exact ⟨y2, (mem_inter.mp hy2).1, fun _ => (mem_inter.mp hy2).2⟩
    · obtain ⟨y2, hy2⟩ := card_pos.mp (by omega : 0 < (Y \ T.1).card)
      exact ⟨y2, hy2, fun h => (hne h).elim⟩
  have hY_le1_of_pref : ∀ (y2 : V) (hy2 : y2 ∈ Y \ T.1),
      (((Y \ T.1) ∩ Y5).Nonempty → y2 ∈ Y5) →
      ∀ M6 : S, (Y5 \ ({y1, y2} ∪ M6.biUnion id)).card ≤ 1 := by
    intro y2 hy2 hy2_pref M6
    have hsub : Y5 \ ({y1, y2} ∪ M6.biUnion id) ⊆ Y5 \ ({y1, y2} : B) :=
      sdiff_subset_sdiff (Subset.refl _) subset_union_left
    refine (card_le_card hsub).trans ?_
    by_cases h1 : (T.1 ∩ Y5).Nonempty
    · have hy1_5 := hy1_pref h1
      have hsub1 : Y5 \ ({y1, y2} : B) ⊆ Y5.erase y1 := fun v hv =>
        mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (by simp [e]), (mem_sdiff.mp hv).1⟩
      have := card_le_card hsub1; rw [card_erase_of_mem hy1_5] at this; omega
    · by_cases h2 : ((Y \ T.1) ∩ Y5).Nonempty
      · have hy2_5 := hy2_pref h2
        have hsub2 : Y5 \ ({y1, y2} : B) ⊆ Y5.erase y2 := fun v hv =>
          mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (by simp [e]), (mem_sdiff.mp hv).1⟩
        have := card_le_card hsub2; rw [card_erase_of_mem hy2_5] at this; omega
      · have hempty : Y5 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvY := (mem_filter.mp hv).1
          by_cases hvT : v ∈ T.1
          · exact h1 ⟨v, mem_inter.mpr ⟨hvT, hv⟩⟩
          · exact h2 ⟨v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvY, hvT⟩, hv⟩⟩
        rw [hempty]; simp
  have hnb_R6_ge2 : ∀ (w : V), w ∈ S6W → ∀ (y2 : V), y2 ∈ Y \ T.1 →
      2 ≤ (nb E w ∩ (W ∪ ((Y \ T.1).erase y2))).card := by
    intro w hw y2 hy2
    let R6 := W ∪ ((Y \ T.1).erase y2)
    have hsub : nb E w \ (nb E w ∩ R6) ⊆ insert y2 T.1 := fun v hv => by
      obtain ⟨hve, hnot⟩ := mem_sdiff.mp hv
      have hnvR : v ∉ R6 := fun h => hnot (mem_inter.mpr ⟨hve, h⟩)
      have hvx0 : v ≠ x0 := fun e => hWY w (mem_filter.mp hw).1 (mem_nb.mpr (pair_comm w x0 ▸ e ▸ mem_nb.mp hve))
      have hvY : v ∈ Y := by
        by_contra hnvY
        exact hnvR (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hnvY]⟩))
      by_cases hvT : v ∈ T.1; exact mem_insert_of_mem hvT
      · by_cases hvy2 : v = y2; exact hvy2 ▸ mem_insert_self _ _
        · exact (hnvR (mem_union_right _ (mem_erase.mpr ⟨hvy2, mem_sdiff.mpr ⟨hvY, hvT⟩⟩))).elim
    have hle4 : (nb E w \ (nb E w ∩ R6)).card ≤ 4 :=
      (card_le_card hsub).trans (by rw [card_insert_of_notMem (mem_sdiff.mp hy2).2, hT3])
    have hsp := card_sdiff_add_card_inter (nb E w) R6
    have h6 : (nb E w).card = 6 := by rw [nb_card hrem2]; exact (mem_filter.mp hw).2
    have heq : nb E w \ (nb E w ∩ R6) = nb E w \ R6 := by ext v; simp [mem_sdiff, mem_inter]
    rw [heq] at hle4; change 2 ≤ (nb E w ∩ R6).card; omega
  -- Helper: from IsMaxMatchIn, U_W is independent in E and if y ∈ Y \ T.1, y ≠ y2, y ∉ cover M6 then y has no edge to U_W
  have hmax_ind : ∀ (y2 : V) (M6 : S),
      IsMaxMatchIn E (W ∪ ((Y \ T.1).erase y2)) M6 →
      ∀ u ∈ W \ M6.biUnion id, ∀ v ∈ W \ M6.biUnion id, ({u, v} : B) ∉ E := by
    intro y2 M6 hmax u hu v hv huv
    have heR : ({u, v} : B) ⊆ W ∪ ((Y \ T.1).erase y2) := fun z hz => by
      rcases (show z = u ∨ z = v by simpa using hz) with rfl | rfl
      · exact mem_union_left _ (mem_sdiff.mp hu).1
      · exact mem_union_left _ (mem_sdiff.mp hv).1
    exact hmax.2 _ huv heR (disjoint_left.mpr fun z hz1 hz2 => by
      rcases (show z = u ∨ z = v by simpa using hz1) with rfl | rfl
      · exact (mem_sdiff.mp hu).2 hz2
      · exact (mem_sdiff.mp hv).2 hz2)
  have hmax_y_no_W : ∀ (y2 : V) (M6 : S),
      IsMaxMatchIn E (W ∪ ((Y \ T.1).erase y2)) M6 →
      ∀ y ∈ (Y \ T.1).erase y2, y ∉ M6.biUnion id →
      ∀ u ∈ W \ M6.biUnion id, ({u, y} : B) ∉ E := by
    intro y2 M6 hmax y hy hyM u hu huy
    have heR : ({u, y} : B) ⊆ W ∪ ((Y \ T.1).erase y2) := fun z hz => by
      rcases (show z = u ∨ z = y by simpa using hz) with rfl | rfl
      · exact mem_union_left _ (mem_sdiff.mp hu).1
      · exact mem_union_right _ hy
    exact hmax.2 _ huy heR (disjoint_left.mpr fun z hz1 hz2 => by
      rcases (show z = u ∨ z = y by simpa using hz1) with rfl | rfl
      · exact (mem_sdiff.mp hu).2 hz2
      · exact hyM hz2)
  change S6W.card = 2 at hS2
  obtain ⟨wa, wb, hab, hS6_eq⟩ := card_eq_two.mp hS2
  have hwaS : wa ∈ S6W := hS6_eq ▸ by simp
  have hwbS : wb ∈ S6W := hS6_eq ▸ by simp
  have hwaW : wa ∈ W := (mem_filter.mp hwaS).1
  have hwbW : wb ∈ W := (mem_filter.mp hwbS).1
  have hS5_le2 : S5W.card ≤ 2 := by
    have hsub : S5W ⊆ W \ S6W := fun u hu => mem_sdiff.mpr ⟨(mem_filter.mp hu).1, fun h6 => by
      have := (mem_filter.mp hu).2; have := (mem_filter.mp h6).2; omega⟩
    have := card_le_card hsub; rw [card_sdiff_of_subset (filter_subset _ _), hW4, hS2] at this; exact this
  by_cases he_ab : ({wa, wb} : B) ∈ E
  · -- Subcase 2.1: {wa, wb} ∈ E
    have hclose21 : ∀ (y2 : V) (hy2 : y2 ∈ Y \ T.1) (M6 : S),
        IsMaxMatchIn E (W ∪ ((Y \ T.1).erase y2)) M6 →
        ({wa, wb} : B) ∈ M6 →
        (Y5 \ ({y1, y2} ∪ M6.biUnion id)).card ≤ 1 →
        (∀ ys ∈ Y5 \ ({y1, y2} ∪ M6.biUnion id), ys ∈ T.1 → (S5W \ M6.biUnion id).card ≤ 1) →
        False := by
      intro y2 hy2 M6 hM6 hab_M6 hYX1 hUW_le1
      let E' := E \ insert ({x0, y1} : B) (insert ({x0, y2} : B) M6)
      have hE'2 : ∀ e ∈ E', e.card = 2 := fun e he => hrem2 e (mem_sdiff.mp he).1
      let UW := S5W \ M6.biUnion id
      let YX := Y5 \ ({y1, y2} ∪ M6.biUnion id)
      have hab_notE' : ({wa, wb} : B) ∉ E' := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_insert_of_mem hab_M6))
      have hUW_ind : ∀ u ∈ UW, ∀ v ∈ UW, ({u, v} : B) ∉ E' := fun u hu v hv he =>
        hmax_ind y2 M6 hM6 u (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hu).1).1, (mem_sdiff.mp hu).2⟩)
          v (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩) (mem_sdiff.mp he).1
      have hfor_ab_UW : IsForestOn E' (({wa, wb} : B) ∪ UW) := by
        refine forest_of_bipartite_deg_le1 hE'2 ?_ hUW_ind ?_
        · refine forest_of_star hE'2 (c := wa) fun e heE' he2 => ?_
          obtain ⟨a, b, hab', rfl⟩ := card_eq_two.mp (hE'2 e heE')
          obtain ⟨ha, hb⟩ := pair_mem_of_inter_card_two hab' he2
          rcases (show a = wa ∨ a = wb by simpa using ha) with ha' | ha' <;>
          rcases (show b = wa ∨ b = wb by simpa using hb) with hb' | hb'
          · exact (hab' (ha'.trans hb'.symm)).elim
          · exact (hab_notE' (ha' ▸ hb' ▸ heE')).elim
          · exact (hab_notE' (pair_comm wb wa ▸ ha' ▸ hb' ▸ heE')).elim
          · exact (hab' (ha'.trans hb'.symm)).elim
        · intro u hu
          by_contra! hgt1
          have heq2 : nb E' u ∩ ({wa, wb} : B) = {wa, wb} := eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hab]; omega)
          have hau : ({wa, u} : B) ∈ E := pair_comm u wa ▸ (mem_sdiff.mp (mem_nb.mp (mem_inter.mp (heq2 ▸ (show wa ∈ ({wa, wb} : B) by simp))).1)).1
          have hbu : ({wb, u} : B) ∈ E := pair_comm u wb ▸ (mem_sdiff.mp (mem_nb.mp (mem_inter.mp (heq2 ▸ (show wb ∈ ({wa, wb} : B) by simp))).1)).1
          exact hno_s5_both_s6_edge wa hwaS wb hwbS u (mem_sdiff.mp hu).1 he_ab hau hbu
      have hforZ : IsForestOn E' ((S6W ∪ UW) ∪ YX) := by
        rw [hS6_eq]
        by_cases hYX_ne : YX.Nonempty
        · obtain ⟨ys, hys⟩ := hYX_ne
          have hYX_eq : YX = {ys} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hys) (by simp; exact hYX1)).symm
          have hys5 : ys ∈ Y5 := (mem_sdiff.mp hys).1
          rw [hYX_eq]
          have hZ_eq : (({wa, wb} : B) ∪ UW) ∪ ({ys} : B) = insert ys (({wa, wb} : B) ∪ UW) := by ext v; simp [or_comm, or_left_comm, or_assoc]
          rw [hZ_eq]
          refine forest_insert_deg_le1 hE'2 hfor_ab_UW ?_
          have hsub_UW : nb E' ys ∩ (({wa, wb} : B) ∪ UW) ⊆ UW := fun v hv => by
            have hveE := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1
            rcases mem_union.mp (mem_inter.mp hv).2 with hab_v | hvU
            · rcases (show v = wa ∨ v = wb by simpa using hab_v) with hv' | hv'
              · exact (hno_s6_edge_ys wa hwaS wb hwbS ys hys5 he_ab (pair_comm ys wa ▸ hv' ▸ hveE)).elim
              · exact (hno_s6_edge_ys wb hwbS wa hwaS ys hys5 (pair_comm wa wb ▸ he_ab) (pair_comm ys wb ▸ hv' ▸ hveE)).elim
            · exact hvU
          by_cases hysT : ys ∈ T.1
          · exact (card_le_card hsub_UW).trans (hUW_le1 ys hys hysT)
          · have hemp : nb E' ys ∩ (({wa, wb} : B) ∪ UW) = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              have hvU := hsub_UW hv
              have hveE := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1
              have hys_not12 : ys ∉ ({y1, y2} : B) := fun h => (mem_sdiff.mp hys).2 (mem_union_left _ h)
              have hys_notM : ys ∉ M6.biUnion id := fun h => (mem_sdiff.mp hys).2 (mem_union_right _ h)
              have hys_er : ys ∈ (Y \ T.1).erase y2 := mem_erase.mpr ⟨fun e => hys_not12 (by simp [e]), mem_sdiff.mpr ⟨(mem_filter.mp hys5).1, hysT⟩⟩
              exact hmax_y_no_W y2 M6 hM6 ys hys_er hys_notM v
                (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hvU).1).1, (mem_sdiff.mp hvU).2⟩) (pair_comm ys v ▸ hveE)
            rw [hemp]; simp
        · rw [not_nonempty_iff_eq_empty.mp hYX_ne, union_empty]; exact hfor_ab_UW
      have hS6_cov : S6W ⊆ M6.biUnion id := by
        rw [hS6_eq]; intro z hz
        rcases (show z = wa ∨ z = wb by simpa using hz) with rfl | rfl
        · exact mem_biUnion.mpr ⟨_, hab_M6, by simp⟩
        · exact mem_biUnion.mpr ⟨_, hab_M6, by simp⟩
      exact x0_full_close_of_good hM hc hA hrx0 hle6 hF3 hfull hi0F hT_blk hTY hy1T hy2 hM6.1 hS6_cov hYX1 hforZ
    by_cases hYT5 : ((Y \ T.1) ∩ Y5).Nonempty
    · obtain ⟨y2, hy2_in⟩ := hYT5
      have hy2 : y2 ∈ Y \ T.1 := (mem_inter.mp hy2_in).1
      have hy2_5 : y2 ∈ Y5 := (mem_inter.mp hy2_in).2
      let R6 := W ∪ ((Y \ T.1).erase y2)
      have hM0 : IsMatchIn E R6 {({wa, wb} : B)} := by
        refine ⟨singleton_subset_iff.mpr he_ab, fun e he => ?_, fun e he f hf hne => (hne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim⟩
        rw [mem_singleton.mp he]; intro z hz
        rcases (show z = wa ∨ z = wb by simpa using hz) with rfl | rfl; exact mem_union_left _ hwaW; exact mem_union_left _ hwbW
      obtain ⟨M6, hM0sub, hM6⟩ := extend_maximal_matching E hrem2 R6 {({wa, wb} : B)} hM0
      exact hclose21 y2 hy2 M6 hM6 (hM0sub (mem_singleton_self _)) (hY_le1_of_pref y2 hy2 (fun _ => hy2_5) M6) fun ys hys hysT => by
        exfalso
        have hys5 : ys ∈ Y5 := (mem_sdiff.mp hys).1
        have hy1_5 : y1 ∈ Y5 := hy1_pref ⟨ys, mem_inter.mpr ⟨hysT, hys5⟩⟩
        have hys_ne1 : ys ≠ y1 := fun e => (mem_sdiff.mp hys).2 (mem_union_left _ (by simp [e]))
        have hys_ne2 : ys ≠ y2 := fun e => (mem_sdiff.mp hys).2 (mem_union_left _ (by simp [e]))
        have hy12 : y1 ≠ y2 := fun e => (mem_sdiff.mp hy2).2 (e ▸ hy1T)
        have hsub3 : ({y1, y2, ys} : B) ⊆ Y5 := fun v hv => by
          rcases (show v = y1 ∨ v = y2 ∨ v = ys by simpa using hv) with rfl | rfl | rfl <;> assumption
        have hle := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [hy12, hys_ne1.symm]), card_pair hys_ne2.symm] at hle; omega
    · -- (Y \ T.1) ∩ Y5 = ∅: free choice of y2 ∈ Y \ T.1!
      by_cases hex_uv : ∃ u1 ∈ S5W, ∃ v1 ∈ Y \ T.1, ({u1, v1} : B) ∈ E
      · obtain ⟨u1, hu1S5, v1, hv1YT, he_u1v1⟩ := hex_uv
        obtain ⟨y2, hy2_er⟩ := card_pos.mp (show 0 < ((Y \ T.1).erase v1).card by rw [card_erase_of_mem hv1YT, hYT4]; omega)
        have hy2 : y2 ∈ Y \ T.1 := (mem_erase.mp hy2_er).2
        have hv1_ne_y2 : v1 ≠ y2 := (mem_erase.mp hy2_er).1.symm
        let R6 := W ∪ ((Y \ T.1).erase y2)
        have hu1W := (mem_filter.mp hu1S5).1
        have hwa_u1 : wa ≠ u1 := fun e => by have := (mem_filter.mp hwaS).2; have := (mem_filter.mp hu1S5).2; rw [e] at *; omega
        have hwb_u1 : wb ≠ u1 := fun e => by have := (mem_filter.mp hwbS).2; have := (mem_filter.mp hu1S5).2; rw [e] at *; omega
        have hdisj_m : Disjoint ({wa, wb} : B) ({u1, v1} : B) := disjoint_left.mpr fun z h1 h2 => by
          rcases (show z = wa ∨ z = wb by simpa using h1) with h1' | h1' <;>
          rcases (show z = u1 ∨ z = v1 by simpa using h2) with h2' | h2'
          · exact hwa_u1 (h1'.symm.trans h2')
          · exact hWY wa hwaW ((h1'.symm.trans h2') ▸ (mem_sdiff.mp hv1YT).1)
          · exact hwb_u1 (h1'.symm.trans h2')
          · exact hWY wb hwbW ((h1'.symm.trans h2') ▸ (mem_sdiff.mp hv1YT).1)
        have hM0 : IsMatchIn E R6 {({wa, wb} : B), ({u1, v1} : B)} := by
          refine ⟨fun e he => ?_, fun e he => ?_, fun e he f hf hne => ?_⟩
          · rcases (show e = {wa, wb} ∨ e = {u1, v1} by simpa using he) with rfl | rfl; exact he_ab; exact he_u1v1
          · rcases (show e = {wa, wb} ∨ e = {u1, v1} by simpa using he) with rfl | rfl <;> intro z hz
            · rcases (show z = wa ∨ z = wb by simpa using hz) with rfl | rfl; exact mem_union_left _ hwaW; exact mem_union_left _ hwbW
            · rcases (show z = u1 ∨ z = v1 by simpa using hz) with rfl | rfl
              · exact mem_union_left _ hu1W
              · exact mem_union_right _ (mem_erase.mpr ⟨hv1_ne_y2, hv1YT⟩)
          · rcases (show e = {wa, wb} ∨ e = {u1, v1} by simpa using he) with rfl | rfl <;>
            rcases (show f = {wa, wb} ∨ f = {u1, v1} by simpa using hf) with rfl | rfl
            · exact (hne rfl).elim
            · exact hdisj_m
            · exact hdisj_m.symm
            · exact (hne rfl).elim
        obtain ⟨M6, hM0sub, hM6⟩ := extend_maximal_matching E hrem2 R6 _ hM0
        have hu1_cov : u1 ∈ M6.biUnion id := mem_biUnion.mpr ⟨({u1, v1} : B), hM0sub (by simp), by simp⟩
        exact hclose21 y2 hy2 M6 hM6 (hM0sub (by simp)) (hY_le1_of_pref y2 hy2 (fun h => (hYT5 h).elim) M6) fun _ _ _ => by
          have hsub : S5W \ M6.biUnion id ⊆ S5W.erase u1 := fun v hv => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ hu1_cov), (mem_sdiff.mp hv).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hu1S5] at this; omega
      · -- No u ∈ S5W has any neighbor in Y \ T.1: then S5W \ M6.biUnion id has card ≤ 1 automatically!
        push Not at hex_uv
        obtain ⟨y2, hy2, hy2_pref⟩ := hpick_y2_pref
        let R6 := W ∪ ((Y \ T.1).erase y2)
        have hM0 : IsMatchIn E R6 {({wa, wb} : B)} := by
          refine ⟨singleton_subset_iff.mpr he_ab, fun e he => ?_, fun e he f hf hne => (hne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim⟩
          rw [mem_singleton.mp he]; intro z hz
          rcases (show z = wa ∨ z = wb by simpa using hz) with rfl | rfl; exact mem_union_left _ hwaW; exact mem_union_left _ hwbW
        obtain ⟨M6, hM0sub, hM6⟩ := extend_maximal_matching E hrem2 R6 {({wa, wb} : B)} hM0
        exact hclose21 y2 hy2 M6 hM6 (hM0sub (mem_singleton_self _)) (hY_le1_of_pref y2 hy2 hy2_pref M6) fun _ _ _ => by
          by_contra! hgt1
          have hUW_eq2 : (S5W \ M6.biUnion id).card = 2 := by have := card_le_card (sdiff_subset (s := S5W) (t := M6.biUnion id)); omega
          obtain ⟨u1, u2, hu12, hUW_eq⟩ := card_eq_two.mp hUW_eq2
          have hu1UW : u1 ∈ S5W \ M6.biUnion id := hUW_eq ▸ by simp
          have hu2UW : u2 ∈ S5W \ M6.biUnion id := hUW_eq ▸ by simp
          have hu1S5 := (mem_sdiff.mp hu1UW).1; have hu1W := (mem_filter.mp hu1S5).1
          have hu2S5 := (mem_sdiff.mp hu2UW).1; have hu2W := (mem_filter.mp hu2S5).1
          have hW_part : W = {wa, wb, u1, u2} := (eq_of_subset_of_card_le (fun z hz => by
            rcases (show z = wa ∨ z = wb ∨ z = u1 ∨ z = u2 by simpa using hz) with rfl | rfl | rfl | rfl <;> assumption)
            (by
              have hwa1 : wa ≠ u1 := fun e => by have := (mem_filter.mp hwaS).2; have := (mem_filter.mp hu1S5).2; rw [e] at *; omega
              have hwa2 : wa ≠ u2 := fun e => by have := (mem_filter.mp hwaS).2; have := (mem_filter.mp hu2S5).2; rw [e] at *; omega
              have hwb1 : wb ≠ u1 := fun e => by have := (mem_filter.mp hwbS).2; have := (mem_filter.mp hu1S5).2; rw [e] at *; omega
              have hwb2 : wb ≠ u2 := fun e => by have := (mem_filter.mp hwbS).2; have := (mem_filter.mp hu2S5).2; rw [e] at *; omega
              rw [card_insert_of_notMem (by simp [hab, hwa1, hwa2]), card_insert_of_notMem (by simp [hwb1, hwb2]), card_pair hu12, hW4])).symm
          have hnot12 : ({u1, u2} : B) ∉ E := hmax_ind y2 M6 hM6 u1 (mem_sdiff.mpr ⟨hu1W, (mem_sdiff.mp hu1UW).2⟩) u2 (mem_sdiff.mpr ⟨hu2W, (mem_sdiff.mp hu2UW).2⟩)
          have hnb_sub : nb E u1 ⊆ T.1 ∪ (nb E u1 ∩ ({wa, wb} : B)) := fun v hv => by
            have hve := mem_nb.mp hv
            have hvx0 : v ≠ x0 := fun e => hWY u1 hu1W (mem_nb.mpr (pair_comm u1 x0 ▸ e ▸ hve))
            by_cases hvY : v ∈ Y
            · by_cases hvT : v ∈ T.1; exact mem_union_left _ hvT
              · exact (hex_uv u1 hu1S5 v (mem_sdiff.mpr ⟨hvY, hvT⟩) hve).elim
            · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
              rw [hW_part] at hvW
              rcases (show v = wa ∨ v = wb ∨ v = u1 ∨ v = u2 by simpa using hvW) with hv' | hv' | hv' | hv'
              · exact mem_union_right _ (mem_inter.mpr ⟨hv, by simp [hv']⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨hv, by simp [hv']⟩)
              · exact (not_self_nb u1 (mem_nb.mpr (mem_sdiff.mp (hv' ▸ hve)).1)).elim
              · exact (hnot12 (hv' ▸ hve)).elim
          have hle1 : (nb E u1 ∩ ({wa, wb} : B)).card ≤ 1 := by
            by_contra! hgt
            have heq2 : nb E u1 ∩ ({wa, wb} : B) = {wa, wb} := eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hab]; omega)
            have hau : ({wa, u1} : B) ∈ E := pair_comm u1 wa ▸ mem_nb.mp (mem_inter.mp (heq2 ▸ (show wa ∈ ({wa, wb} : B) by simp))).1
            have hbu : ({wb, u1} : B) ∈ E := pair_comm u1 wb ▸ mem_nb.mp (mem_inter.mp (heq2 ▸ (show wb ∈ ({wa, wb} : B) by simp))).1
            exact hno_s5_both_s6_edge wa hwaS wb hwbS u1 hu1S5 he_ab hau hbu
          have hle4 := (card_le_card hnb_sub).trans (card_union_le _ _)
          rw [nb_card hrem2, hT3] at hle4; change rdeg M A u1 ≤ _ at hle4; have := (mem_filter.mp hu1S5).2; omega
  · -- Subcase 2.2: {wa, wb} ∉ E! Clean 4-case choice of (va, vb)!
    obtain ⟨y2, hy2, hy2_pref⟩ := hpick_y2_pref
    let R6 := W ∪ ((Y \ T.1).erase y2)
    -- Helper: given (va, vb) forming a 2-edge matching {{wa, va}, {wb, vb}} in E[R6], extend to M6 and close under any of the 4 conditions
    have hbuild22 : ∀ (va vb : V),
        va ∈ R6 → vb ∈ R6 → ({wa, va} : B) ∈ E → ({wb, vb} : B) ∈ E →
        Disjoint ({wa, va} : B) ({wb, vb} : B) →
        ∃ M6 : S, ({wa, va} : B) ∈ M6 ∧ ({wb, vb} : B) ∈ M6 ∧ IsMaxMatchIn E R6 M6 := by
      intro va vb hvaR hvbR he_a he_b hdisj
      have hM0 : IsMatchIn E R6 {({wa, va} : B), ({wb, vb} : B)} := by
        refine ⟨fun e he => ?_, fun e he => ?_, fun e he f hf hne => ?_⟩
        · rcases (show e = {wa, va} ∨ e = {wb, vb} by simpa using he) with rfl | rfl; exact he_a; exact he_b
        · rcases (show e = {wa, va} ∨ e = {wb, vb} by simpa using he) with rfl | rfl <;> intro z hz
          · rcases (show z = wa ∨ z = va by simpa using hz) with rfl | rfl; exact mem_union_left _ hwaW; exact hvaR
          · rcases (show z = wb ∨ z = vb by simpa using hz) with rfl | rfl; exact mem_union_left _ hwbW; exact hvbR
        · rcases (show e = {wa, va} ∨ e = {wb, vb} by simpa using he) with rfl | rfl <;>
          rcases (show f = {wa, va} ∨ f = {wb, vb} by simpa using hf) with rfl | rfl
          · exact (hne rfl).elim
          · exact hdisj
          · exact hdisj.symm
          · exact (hne rfl).elim
      obtain ⟨M6, hM0sub, hM6⟩ := extend_maximal_matching E hrem2 R6 _ hM0
      exact ⟨M6, hM0sub (by simp), hM0sub (by simp), hM6⟩
    have hclose22_one_side : ∀ (wp wq : V) (hwpS : wp ∈ S6W) (hwqS : wq ∈ S6W) (hpq : wp ≠ wq)
        (hS6_pq : S6W = {wp, wq}) (hpq_notE : ({wp, wq} : B) ∉ E)
        (M6 : S) (hM6 : IsMaxMatchIn E R6 M6) (hwp_cov : wp ∈ M6.biUnion id) (hwq_cov : wq ∈ M6.biUnion id)
        (hUW_le1 : (S5W \ M6.biUnion id).card ≤ 1)
        (hwq_no_UW : ∀ u ∈ S5W \ M6.biUnion id, ({wq, u} : B) ∉ E), False := by
      intro wp wq hwpS hwqS hpq hS6_pq hpq_notE M6 hM6 hwp_cov hwq_cov hUW_le1 hwq_no_UW
      let E' := E \ insert ({x0, y1} : B) (insert ({x0, y2} : B) M6)
      have hE'2 : ∀ e ∈ E', e.card = 2 := fun e he => hrem2 e (mem_sdiff.mp he).1
      let UW := S5W \ M6.biUnion id
      let YX := Y5 \ ({y1, y2} ∪ M6.biUnion id)
      have hYX1 : YX.card ≤ 1 := hY_le1_of_pref y2 hy2 hy2_pref M6
      have hUW_ind : ∀ u ∈ UW, ∀ v ∈ UW, ({u, v} : B) ∉ E' := fun u hu v hv he =>
        hmax_ind y2 M6 hM6 u (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hu).1).1, (mem_sdiff.mp hu).2⟩)
          v (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩) (mem_sdiff.mp he).1
      have hfor_rest : IsForestOn E' (({wp} : B) ∪ UW ∪ YX) := by
        by_cases hYX_ne : YX.Nonempty
        · obtain ⟨ys, hys⟩ := hYX_ne
          have hYX_eq : YX = {ys} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hys) (by simp; exact hYX1)).symm
          have hys5 : ys ∈ Y5 := (mem_sdiff.mp hys).1
          rw [hYX_eq]
          by_cases hwpy : ({wp, ys} : B) ∈ E
          · have heq : ({wp} : B) ∪ UW ∪ ({ys} : B) = ({wp, ys} : B) ∪ UW := by ext v; simp [or_comm, or_left_comm, or_assoc]
            rw [heq]
            refine forest_of_bipartite_deg_le1 hE'2 ?_ hUW_ind ?_
            · refine forest_of_star hE'2 (c := wp) fun e heE' he2 => ?_
              obtain ⟨a, b, hab', rfl⟩ := card_eq_two.mp (hE'2 e heE')
              obtain ⟨ha, hb⟩ := pair_mem_of_inter_card_two hab' he2
              rcases (show a = wp ∨ a = ys by simpa using ha) with ha' | ha'
              · simp [ha']
              · rcases (show b = wp ∨ b = ys by simpa using hb) with hb' | hb'
                · simp [hb']
                · exact (hab' (ha'.trans hb'.symm)).elim
            · intro u hu
              by_contra! hgt1
              have hne_wy : wp ≠ ys := fun e => hWY wp (mem_filter.mp hwpS).1 (e ▸ (mem_filter.mp hys5).1)
              have heq2 : nb E' u ∩ ({wp, ys} : B) = {wp, ys} := eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hne_wy]; omega)
              have hpu : ({wp, u} : B) ∈ E := pair_comm u wp ▸ (mem_sdiff.mp (mem_nb.mp (mem_inter.mp (heq2 ▸ (show wp ∈ ({wp, ys} : B) by simp))).1)).1
              have huy : ({u, ys} : B) ∈ E := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp (heq2 ▸ (show ys ∈ ({wp, ys} : B) by simp))).1)).1
              exact hno_tri_s6_s5_ys wp hwpS u (mem_sdiff.mp hu).1 ys hys5 hwpy hpu huy
          · have heq : ({wp} : B) ∪ UW ∪ ({ys} : B) = insert wp (({ys} : B) ∪ UW) := by ext v; simp [or_comm, or_left_comm, or_assoc]
            rw [heq]
            refine forest_insert_deg_le1 hE'2 ?_ ?_
            · refine forest_of_star hE'2 (c := ys) fun e heE' he2 => ?_
              obtain ⟨a, b, hab', rfl⟩ := card_eq_two.mp (hE'2 e heE')
              obtain ⟨ha', hb'⟩ := pair_mem_of_inter_card_two hab' he2
              rcases mem_union.mp ha' with ha | ha <;>
              rcases mem_union.mp hb' with hb | hb
              · rw [mem_singleton] at ha hb; exact (hab' (ha.trans hb.symm)).elim
              · rw [mem_singleton] at ha; simp [ha]
              · rw [mem_singleton] at hb; simp [hb]
              · exact (hUW_ind a ha b hb heE').elim
            · have hsub : nb E' wp ∩ (({ys} : B) ∪ UW) ⊆ UW := fun v hv => by
                have hveE := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1
                rcases mem_union.mp (mem_inter.mp hv).2 with hvy | hvU
                · exact (hwpy (mem_singleton.mp hvy ▸ hveE)).elim
                · exact hvU
              exact (card_le_card hsub).trans hUW_le1
        · rw [not_nonempty_iff_eq_empty.mp hYX_ne, union_empty]
          refine forest_of_star hE'2 (c := wp) fun e heE' he2 => ?_
          obtain ⟨a, b, hab', rfl⟩ := card_eq_two.mp (hE'2 e heE')
          obtain ⟨ha', hb'⟩ := pair_mem_of_inter_card_two hab' he2
          rcases mem_union.mp ha' with ha | ha <;>
          rcases mem_union.mp hb' with hb | hb
          · rw [mem_singleton] at ha hb; exact (hab' (ha.trans hb.symm)).elim
          · rw [mem_singleton] at ha; simp [ha]
          · rw [mem_singleton] at hb; simp [hb]
          · exact (hUW_ind a ha b hb heE').elim
      have hforZ : IsForestOn E' ((S6W ∪ UW) ∪ YX) := by
        have heq : (S6W ∪ UW) ∪ YX = insert wq (({wp} : B) ∪ UW ∪ YX) := by rw [hS6_pq]; ext v; simp [or_comm, or_left_comm, or_assoc]
        rw [heq]
        refine forest_insert_deg_le1 hE'2 hfor_rest ?_
        have hsub : nb E' wq ∩ (({wp} : B) ∪ UW ∪ YX) ⊆ YX := fun v hv => by
          have hveE := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1
          rcases mem_union.mp (mem_inter.mp hv).2 with h1 | hvY
          · rcases mem_union.mp h1 with hvp | hvU
            · exact (hpq_notE (pair_comm wq wp ▸ mem_singleton.mp hvp ▸ hveE)).elim
            · exact (hwq_no_UW v hvU hveE).elim
          · exact hvY
        exact (card_le_card hsub).trans hYX1
      have hS6_cov : S6W ⊆ M6.biUnion id := by
        rw [hS6_pq]; intro z hz; rcases (show z = wp ∨ z = wq by simpa using hz) with rfl | rfl; exact hwp_cov; exact hwq_cov
      exact x0_full_close_of_good hM hc hA hrx0 hle6 hF3 hfull hi0F hT_blk hTY hy1T hy2 hM6.1 hS6_cov hYX1 hforZ
    -- Case split on S5W neighbors of wa and wb
    by_cases ha_s5 : ∃ u1 ∈ S5W, ({wa, u1} : B) ∈ E
    · obtain ⟨u1, hu1S5, he_au1⟩ := ha_s5
      have hu1W := (mem_filter.mp hu1S5).1
      have hwa_u1 : wa ≠ u1 := mem_pair_ne (mem_sdiff.mp he_au1).1
      have hwb_u1 : wb ≠ u1 := fun e => by have := (mem_filter.mp hwbS).2; have := (mem_filter.mp hu1S5).2; rw [e] at *; omega
      by_cases hb_s5 : ∃ u2 ∈ S5W.erase u1, ({wb, u2} : B) ∈ E
      · -- Sub-subcase 1: wa-u1, wb-u2 (UW = ∅!)
        obtain ⟨u2, hu2_er, he_bu2⟩ := hb_s5
        have hu2S5 := (mem_erase.mp hu2_er).2; have hu21 := (mem_erase.mp hu2_er).1
        have hu2W := (mem_filter.mp hu2S5).1
        have hwa_u2 : wa ≠ u2 := fun e => by have := (mem_filter.mp hwaS).2; have := (mem_filter.mp hu2S5).2; rw [e] at *; omega
        have hdisj : Disjoint ({wa, u1} : B) ({wb, u2} : B) := disjoint_left.mpr fun z h1 h2 => by
          rcases (show z = wa ∨ z = u1 by simpa using h1) with rfl | rfl <;>
          rcases (show z = wb ∨ z = u2 by simpa using h2) with h | h
          · exact hab h
          · exact hwa_u2 h
          · exact hwb_u1 h.symm
          · exact hu21 h.symm
        obtain ⟨M6, haM, hbM, hM6⟩ := hbuild22 u1 u2 (mem_union_left _ hu1W) (mem_union_left _ hu2W) he_au1 he_bu2 hdisj
        have hu1_cov : u1 ∈ M6.biUnion id := mem_biUnion.mpr ⟨_, haM, by simp⟩
        have hu2_cov : u2 ∈ M6.biUnion id := mem_biUnion.mpr ⟨_, hbM, by simp⟩
        have hUW0 : S5W \ M6.biUnion id = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hsub : S5W \ M6.biUnion id ⊆ (S5W.erase u1).erase u2 := fun z hz =>
            mem_erase.mpr ⟨fun e => (mem_sdiff.mp hz).2 (e ▸ hu2_cov), mem_erase.mpr ⟨fun e => (mem_sdiff.mp hz).2 (e ▸ hu1_cov), (mem_sdiff.mp hz).1⟩⟩
          have h0 : (S5W \ M6.biUnion id).card = 0 := by
            have := card_le_card hsub; rw [card_erase_of_mem hu2_er, card_erase_of_mem hu1S5] at this; omega
          rw [card_eq_zero.mp h0] at hv; exact notMem_empty _ hv
        exact hclose22_one_side wa wb hwaS hwbS hab hS6_eq he_ab M6 hM6
          (mem_biUnion.mpr ⟨_, haM, by simp⟩) (mem_biUnion.mpr ⟨_, hbM, by simp⟩)
          (by rw [hUW0]; simp) (fun u hu => by rw [hUW0] at hu; exact (notMem_empty _ hu).elim)
      · -- Sub-subcase 2: wa-u1, wb has no neighbor in S5W.erase u1; pick vb ∈ (nb E wb ∩ R6).erase u1
        push Not at hb_s5
        obtain ⟨vb, hvb_er⟩ := card_pos.mp (show 0 < ((nb E wb ∩ R6).erase u1).card by
          have h2 : 2 ≤ (nb E wb ∩ R6).card := hnb_R6_ge2 wb hwbS y2 hy2
          by_cases h : u1 ∈ nb E wb ∩ R6; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
        have hvb_ne_u1 := (mem_erase.mp hvb_er).1
        have hvb_in := (mem_erase.mp hvb_er).2
        have he_bvb : ({wb, vb} : B) ∈ E := mem_nb.mp (mem_inter.mp hvb_in).1
        have hvb_ne_wa : vb ≠ wa := fun e => he_ab (pair_comm wb wa ▸ e ▸ he_bvb)
        have hdisj : Disjoint ({wa, u1} : B) ({wb, vb} : B) := disjoint_left.mpr fun z h1 h2 => by
          rcases (show z = wa ∨ z = u1 by simpa using h1) with rfl | rfl <;>
          rcases (show z = wb ∨ z = vb by simpa using h2) with h | h
          · exact hab h
          · exact hvb_ne_wa h.symm
          · exact hwb_u1 h.symm
          · exact hvb_ne_u1 h.symm
        obtain ⟨M6, haM, hbM, hM6⟩ := hbuild22 u1 vb (mem_union_left _ hu1W) (mem_inter.mp hvb_in).2 he_au1 he_bvb hdisj
        have hu1_cov : u1 ∈ M6.biUnion id := mem_biUnion.mpr ⟨_, haM, by simp⟩
        exact hclose22_one_side wa wb hwaS hwbS hab hS6_eq he_ab M6 hM6
          (mem_biUnion.mpr ⟨_, haM, by simp⟩) (mem_biUnion.mpr ⟨_, hbM, by simp⟩)
          (by
            have hsub : S5W \ M6.biUnion id ⊆ S5W.erase u1 := fun z hz => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hz).2 (e ▸ hu1_cov), (mem_sdiff.mp hz).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem hu1S5] at this; omega)
          (fun u hu => hb_s5 u (mem_erase.mpr ⟨fun e => (mem_sdiff.mp hu).2 (e ▸ hu1_cov), (mem_sdiff.mp hu).1⟩))
    · push Not at ha_s5
      by_cases hb_s5 : ∃ u1 ∈ S5W, ({wb, u1} : B) ∈ E
      · -- Sub-subcase 3: wb-u1, wa has no neighbor in S5W
        obtain ⟨u1, hu1S5, he_bu1⟩ := hb_s5
        have hu1W := (mem_filter.mp hu1S5).1
        have hwa_u1 : wa ≠ u1 := fun e => by have := (mem_filter.mp hwaS).2; have := (mem_filter.mp hu1S5).2; rw [e] at *; omega
        obtain ⟨va, hva_er⟩ := card_pos.mp (show 0 < ((nb E wa ∩ R6).erase u1).card by
          have h2 : 2 ≤ (nb E wa ∩ R6).card := hnb_R6_ge2 wa hwaS y2 hy2
          by_cases h : u1 ∈ nb E wa ∩ R6; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
        have hva_ne_u1 := (mem_erase.mp hva_er).1
        have hva_in := (mem_erase.mp hva_er).2
        have he_ava : ({wa, va} : B) ∈ E := mem_nb.mp (mem_inter.mp hva_in).1
        have hva_ne_wb : va ≠ wb := fun e => he_ab (e ▸ he_ava)
        have hdisj : Disjoint ({wa, va} : B) ({wb, u1} : B) := disjoint_left.mpr fun z h1 h2 => by
          rcases (show z = wa ∨ z = va by simpa using h1) with rfl | rfl <;>
          rcases (show z = wb ∨ z = u1 by simpa using h2) with h | h
          · exact hab h
          · exact hwa_u1 h
          · exact hva_ne_wb h
          · exact hva_ne_u1 h
        obtain ⟨M6, haM, hbM, hM6⟩ := hbuild22 va u1 (mem_inter.mp hva_in).2 (mem_union_left _ hu1W) he_ava he_bu1 hdisj
        have hu1_cov : u1 ∈ M6.biUnion id := mem_biUnion.mpr ⟨_, hbM, by simp⟩
        exact hclose22_one_side wb wa hwbS hwaS hab.symm (by rw [hS6_eq]; ext v; simp [or_comm]) (fun h => he_ab (pair_comm wb wa ▸ h)) M6 hM6
          (mem_biUnion.mpr ⟨_, hbM, by simp⟩) (mem_biUnion.mpr ⟨_, haM, by simp⟩)
          (by
            have hsub : S5W \ M6.biUnion id ⊆ S5W.erase u1 := fun z hz => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hz).2 (e ▸ hu1_cov), (mem_sdiff.mp hz).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem hu1S5] at this; omega)
          (fun u hu => ha_s5 u (mem_sdiff.mp hu).1)
      · -- Sub-subcase 4: neither wa nor wb has any neighbor in S5W! Star centered at YX!
        push Not at hb_s5
        obtain ⟨va, hva⟩ := card_pos.mp (by have := hnb_R6_ge2 wa hwaS y2 hy2; change 0 < (nb E wa ∩ (W ∪ ((Y \ T.1).erase y2))).card; omega)
        obtain ⟨vb, hvb_er⟩ := card_pos.mp (show 0 < ((nb E wb ∩ R6).erase va).card by
          have h2 : 2 ≤ (nb E wb ∩ R6).card := hnb_R6_ge2 wb hwbS y2 hy2
          by_cases h : va ∈ nb E wb ∩ R6; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega)
        have hvb_ne_va := (mem_erase.mp hvb_er).1
        have hvb_in := (mem_erase.mp hvb_er).2
        have he_ava : ({wa, va} : B) ∈ E := mem_nb.mp (mem_inter.mp hva).1
        have he_bvb : ({wb, vb} : B) ∈ E := mem_nb.mp (mem_inter.mp hvb_in).1
        have hva_ne_wb : va ≠ wb := fun e => he_ab (e ▸ he_ava)
        have hvb_ne_wa : vb ≠ wa := fun e => he_ab (pair_comm wb wa ▸ e ▸ he_bvb)
        have hdisj : Disjoint ({wa, va} : B) ({wb, vb} : B) := disjoint_left.mpr fun z h1 h2 => by
          rcases (show z = wa ∨ z = va by simpa using h1) with rfl | rfl <;>
          rcases (show z = wb ∨ z = vb by simpa using h2) with h | h
          · exact hab h
          · exact hvb_ne_wa h.symm
          · exact hva_ne_wb h
          · exact hvb_ne_va h.symm
        obtain ⟨M6, haM, hbM, hM6⟩ := hbuild22 va vb (mem_inter.mp hva).2 (mem_inter.mp hvb_in).2 he_ava he_bvb hdisj
        let E' := E \ insert ({x0, y1} : B) (insert ({x0, y2} : B) M6)
        have hE'2 : ∀ e ∈ E', e.card = 2 := fun e he => hrem2 e (mem_sdiff.mp he).1
        let UW := S5W \ M6.biUnion id
        let YX := Y5 \ ({y1, y2} ∪ M6.biUnion id)
        have hYX1 : YX.card ≤ 1 := hY_le1_of_pref y2 hy2 hy2_pref M6
        have hSW_ind : ∀ a ∈ S6W ∪ UW, ∀ b ∈ S6W ∪ UW, ({a, b} : B) ∉ E' := by
          intro a ha b hb he
          have heE := (mem_sdiff.mp he).1
          have hab' : a ≠ b := mem_pair_ne (mem_sdiff.mp heE).1
          rcases mem_union.mp ha with ha6 | ha5 <;> rcases mem_union.mp hb with hb6 | hb5
          · rw [hS6_eq] at ha6 hb6
            rcases (show a = wa ∨ a = wb by simpa using ha6) with ha' | ha' <;>
            rcases (show b = wa ∨ b = wb by simpa using hb6) with hb' | hb'
            · exact hab' (ha'.trans hb'.symm)
            · exact he_ab (ha' ▸ hb' ▸ heE)
            · exact he_ab (pair_comm wb wa ▸ ha' ▸ hb' ▸ heE)
            · exact hab' (ha'.trans hb'.symm)
          · rw [hS6_eq] at ha6
            rcases (show a = wa ∨ a = wb by simpa using ha6) with ha' | ha'
            · exact ha_s5 b (mem_sdiff.mp hb5).1 (ha' ▸ heE)
            · exact hb_s5 b (mem_sdiff.mp hb5).1 (ha' ▸ heE)
          · rw [hS6_eq] at hb6
            rcases (show b = wa ∨ b = wb by simpa using hb6) with hb' | hb'
            · exact ha_s5 a (mem_sdiff.mp ha5).1 (pair_comm a wa ▸ hb' ▸ heE)
            · exact hb_s5 a (mem_sdiff.mp ha5).1 (pair_comm a wb ▸ hb' ▸ heE)
          · exact hmax_ind y2 M6 hM6 a (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp ha5).1).1, (mem_sdiff.mp ha5).2⟩)
              b (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hb5).1).1, (mem_sdiff.mp hb5).2⟩) heE
        have hforZ : IsForestOn E' ((S6W ∪ UW) ∪ YX) := by
          by_cases hYX_ne : YX.Nonempty
          · obtain ⟨ys, hys⟩ := hYX_ne
            have hYX_eq : YX = {ys} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hys) (by simp; exact hYX1)).symm
            refine forest_of_star hE'2 (c := ys) fun e heE' he2 => ?_
            obtain ⟨a, b, hab', rfl⟩ := card_eq_two.mp (hE'2 e heE')
            obtain ⟨ha', hb'⟩ := pair_mem_of_inter_card_two hab' he2
            rcases mem_union.mp ha' with ha | ha <;>
            rcases mem_union.mp hb' with hb | hb
            · exact (hSW_ind a ha b hb heE').elim
            · rw [hYX_eq, mem_singleton] at hb; simp [hb]
            · rw [hYX_eq, mem_singleton] at ha; simp [ha]
            · rw [hYX_eq, mem_singleton] at ha hb; exact (hab' (ha.trans hb.symm)).elim
          · rw [not_nonempty_iff_eq_empty.mp hYX_ne, union_empty]
            refine forest_of_star hE'2 (c := x0) fun e heE' he2 => ?_
            obtain ⟨a, b, hab', rfl⟩ := card_eq_two.mp (hE'2 e heE')
            obtain ⟨ha', hb'⟩ := pair_mem_of_inter_card_two hab' he2
            exact (hSW_ind a ha' b hb' heE').elim
        have hS6_cov : S6W ⊆ M6.biUnion id := by
          rw [hS6_eq]; intro z hz; rcases (show z = wa ∨ z = wb by simpa using hz) with rfl | rfl
          · exact mem_biUnion.mpr ⟨_, haM, by simp⟩
          · exact mem_biUnion.mpr ⟨_, hbM, by simp⟩
        exact x0_full_close_of_good hM hc hA hrx0 hle6 hF3 hfull hi0F hT_blk hTY hy1T hy2 hM6.1 hS6_cov hYX1 hforZ


set_option maxHeartbeats 1000000 in
private lemma x0_full_absorb {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle6 : ∀ v, v ≠ x0 → rdeg M A v ≤ 6)
    (hrx0 : rdeg M A x0 = 7)
    (hfull : ∀ i ∈ (univ : Finset I) \ used c A x0, nb (remaining M A) x0 ⊆ cover c i) : False := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let U := used c A x0
  let F := (univ : Finset I) \ U
  let S6W := W.filter fun w => rdeg M A w = 6
  let S5W := W.filter fun w => rdeg M A w = 5
  let Y5 := Y.filter fun y => rdeg M A y = 5
  have hrem2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx0
  obtain ⟨B0, w1, w2, w3, w4, c0, c1, c2, hx0B0, hB0_eq, hB0c, hp1A, hp2A,
    hWeq, hUeq, hw12, hw13, hw14, hw23, hw24, hw34, hu01, hu02, hu12, hU3, hF3, hW4⟩ :=
    x0_full_W_decomp hL hM hx0_pd hc hpos hcsz3 hA hrx0 hfull
  change W = {w1, w2, w3, w4} at hWeq; change U = {c0, c1, c2} at hUeq
  change U.card = 3 at hU3; change F.card = 3 at hF3; change W.card = 4 at hW4
  have hFcsz3 := x0_full_F_csz3 hL hM hc hcsz3 hA hrx0 (by change 2 ≤ F.card; omega) hfull
  obtain ⟨i0, hi0F, T, hT_blk, hTY, hT3⟩ := x0_full_exists_T_in_Y hL hM hc hpos hA hrx0 hF3 hfull hFcsz3
  have hY5_le2 : Y5.card ≤ 2 := x0_full_Y_s5_le2 hL hM hx0_pd hc hpos hcsz3 hA hmin hrx0 hfull
  have hS6W_le2 : S6W.card ≤ 2 := x0_full_W_s6_le2 hL hM hx0_pd huniq hc hpos hcsz3 hA hmin hrx0 hfull
  have hWx0 : ∀ w ∈ W, w ≠ x0 := fun w hw e => (mem_sdiff.mp hw).2 (e ▸ mem_insert_self _ _)
  have hWY : ∀ w ∈ W, w ∉ Y := fun w hw hY => (mem_sdiff.mp hw).2 (mem_insert_of_mem hY)
  have hYT4 : (Y \ T.1).card = 4 := by rw [card_sdiff_of_subset hTY, hY7, hT3]
  have hW_hits_U : ∀ w ∈ W, (used c A w ∩ U).Nonempty := fun w hw => by
    rw [hWeq] at hw
    rcases (show w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4 by simpa using hw) with hw' | hw' | hw' | hw'
    · rw [hw']; exact ⟨c0, mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, by simp [hB0_eq], hB0c⟩), by rw [hUeq]; simp⟩⟩
    · rw [hw']; exact ⟨c0, mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨B0, by simp [hB0_eq], hB0c⟩), by rw [hUeq]; simp⟩⟩
    · rw [hw']; exact ⟨c1, mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨({x0, w3}, c1), hp1A, by simp, rfl⟩), by rw [hUeq]; simp⟩⟩
    · rw [hw']; exact ⟨c2, mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨({x0, w4}, c2), hp2A, by simp, rfl⟩), by rw [hUeq]; simp⟩⟩
  have hY5_used_F : ∀ y ∈ Y5, used c A y = F := fun y hy =>
    (x0_full_Y_s5_info hM hc hA hF3 hfull (mem_filter.mp hy).1 (mem_filter.mp hy).2).1
  have hU_sub_of_Y5 : ∀ w ∈ W, ∀ y ∈ Y5, ({w, y} : B) ∈ E → U ⊆ used c A w := fun w _ y hy he u hu => by
    have hun := no_add hA hmin he
    have huF : u ∉ used c A y := by rw [hY5_used_F y hy]; exact fun h => (mem_sdiff.mp h).2 hu
    exact (mem_union.mp (hun ▸ mem_univ u)).resolve_right huF
  have hno_s6_edge_ys : ∀ wa ∈ S6W, ∀ wb ∈ S6W, ∀ y ∈ Y5, ({wa, wb} : B) ∈ E → ({wa, y} : B) ∉ E := by
    intro wa hwa wb hwb y hy hab hay
    have hUsub := hU_sub_of_Y5 wa (mem_filter.mp hwa).1 y hy hay
    have hUa3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wa (hWx0 wa (mem_filter.mp hwa).1) (mem_filter.mp hwa).2).2
    have hUb3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wb (hWx0 wb (mem_filter.mp hwb).1) (mem_filter.mp hwb).2).2
    have hUa_eq : used c A wa = U := (eq_of_subset_of_card_le hUsub (by omega)).symm
    have hFsub : F ⊆ used c A wb := fun j hj =>
      (mem_union.mp (no_add hA hmin hab ▸ mem_univ j)).resolve_left (by rw [hUa_eq]; exact (mem_sdiff.mp hj).2)
    have hUb_eq : used c A wb = F := (eq_of_subset_of_card_le hFsub (by omega)).symm
    obtain ⟨u, hu⟩ := hW_hits_U wb (mem_filter.mp hwb).1
    rw [hUb_eq] at hu; exact (mem_sdiff.mp (mem_inter.mp hu).1).2 (mem_inter.mp hu).2
  have hno_tri_s6_s5_ys : ∀ wa ∈ S6W, ∀ u ∈ S5W, ∀ y ∈ Y5,
      ({wa, y} : B) ∈ E → ({wa, u} : B) ∈ E → ({u, y} : B) ∉ E := by
    intro wa hwa u hu y hy hay hau huy
    have hUsub_a := hU_sub_of_Y5 wa (mem_filter.mp hwa).1 y hy hay
    have hUsub_u := hU_sub_of_Y5 u (mem_filter.mp hu).1 y hy huy
    have hUa3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wa (hWx0 wa (mem_filter.mp hwa).1) (mem_filter.mp hwa).2).2
    have hUu4 := (x0_full_used_le_of_rdeg hM huniq hc hA).2 u (hWx0 u (mem_filter.mp hu).1) (mem_filter.mp hu).2
    have hUa_eq : used c A wa = U := (eq_of_subset_of_card_le hUsub_a (by omega)).symm
    have hFsub_u : F ⊆ used c A u := fun j hj =>
      (mem_union.mp (no_add hA hmin hau ▸ mem_univ j)).resolve_left (by rw [hUa_eq]; exact (mem_sdiff.mp hj).2)
    have huniv : univ ⊆ used c A u := fun j _ => by
      by_cases hjU : j ∈ U; exact hUsub_u hjU; exact hFsub_u (mem_sdiff.mpr ⟨mem_univ _, hjU⟩)
    have := card_le_card huniv; rw [card_univ, Fintype.card_fin] at this; omega
  have hno_s5_both_s6_edge : ∀ wa ∈ S6W, ∀ wb ∈ S6W, ∀ u ∈ S5W,
      ({wa, wb} : B) ∈ E → ({wa, u} : B) ∈ E → ({wb, u} : B) ∉ E := by
    intro wa hwa wb hwb u hu hab hau hbu
    have hUa3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wa (hWx0 wa (mem_filter.mp hwa).1) (mem_filter.mp hwa).2).2
    have hUb3 := ((x0_full_used_le_of_rdeg hM huniq hc hA).1 wb (hWx0 wb (mem_filter.mp hwb).1) (mem_filter.mp hwb).2).2
    have hUu4 := (x0_full_used_le_of_rdeg hM huniq hc hA).2 u (hWx0 u (mem_filter.mp hu).1) (mem_filter.mp hu).2
    have hun_ab := no_add hA hmin hab
    have hdisj : Disjoint (used c A wa) (used c A wb) := by
      have h := card_union_add_card_inter (used c A wa) (used c A wb)
      rw [hun_ab, card_univ, Fintype.card_fin] at h
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have huniv : univ ⊆ used c A u := fun j _ => by
      by_cases hja : j ∈ used c A wa
      · exact (mem_union.mp (no_add hA hmin hbu ▸ mem_univ j)).resolve_left (disjoint_left.mp hdisj hja)
      · exact (mem_union.mp (no_add hA hmin hau ▸ mem_univ j)).resolve_left hja
    have := card_le_card huniv; rw [card_univ, Fintype.card_fin] at this; omega
  -- Helper: pick y1 ∈ T.1 preferring T.1 ∩ Y5
  have hpick_y1 : ∃ y1 ∈ T.1, (T.1 ∩ Y5).Nonempty → y1 ∈ Y5 := by
    by_cases hne : (T.1 ∩ Y5).Nonempty
    · obtain ⟨y1, hy1⟩ := hne; exact ⟨y1, (mem_inter.mp hy1).1, fun _ => (mem_inter.mp hy1).2⟩
    · obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < T.1.card)
      exact ⟨y1, hy1, fun h => (hne h).elim⟩
  obtain ⟨y1, hy1T, hy1_pref⟩ := hpick_y1
  have hpick_y2_pref : ∃ y2 ∈ Y \ T.1, ((Y \ T.1) ∩ Y5).Nonempty → y2 ∈ Y5 := by
    by_cases hne : ((Y \ T.1) ∩ Y5).Nonempty
    · obtain ⟨y2, hy2⟩ := hne; exact ⟨y2, (mem_inter.mp hy2).1, fun _ => (mem_inter.mp hy2).2⟩
    · obtain ⟨y2, hy2⟩ := card_pos.mp (by omega : 0 < (Y \ T.1).card)
      exact ⟨y2, hy2, fun h => (hne h).elim⟩
  have hY_le1_of_pref : ∀ (y2 : V) (hy2 : y2 ∈ Y \ T.1),
      (((Y \ T.1) ∩ Y5).Nonempty → y2 ∈ Y5) →
      ∀ M6 : S, (Y5 \ ({y1, y2} ∪ M6.biUnion id)).card ≤ 1 := by
    intro y2 hy2 hy2_pref M6
    have hsub : Y5 \ ({y1, y2} ∪ M6.biUnion id) ⊆ Y5 \ ({y1, y2} : B) :=
      sdiff_subset_sdiff (Subset.refl _) subset_union_left
    refine (card_le_card hsub).trans ?_
    by_cases h1 : (T.1 ∩ Y5).Nonempty
    · have hy1_5 := hy1_pref h1
      have hsub1 : Y5 \ ({y1, y2} : B) ⊆ Y5.erase y1 := fun v hv =>
        mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (by simp [e]), (mem_sdiff.mp hv).1⟩
      have := card_le_card hsub1; rw [card_erase_of_mem hy1_5] at this; omega
    · by_cases h2 : ((Y \ T.1) ∩ Y5).Nonempty
      · have hy2_5 := hy2_pref h2
        have hsub2 : Y5 \ ({y1, y2} : B) ⊆ Y5.erase y2 := fun v hv =>
          mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (by simp [e]), (mem_sdiff.mp hv).1⟩
        have := card_le_card hsub2; rw [card_erase_of_mem hy2_5] at this; omega
      · have hempty : Y5 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvY := (mem_filter.mp hv).1
          by_cases hvT : v ∈ T.1
          · exact h1 ⟨v, mem_inter.mpr ⟨hvT, hv⟩⟩
          · exact h2 ⟨v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvY, hvT⟩, hv⟩⟩
        rw [hempty]; simp
  have hnb_R6_ge2 : ∀ (w : V), w ∈ S6W → ∀ (y2 : V), y2 ∈ Y \ T.1 →
      2 ≤ (nb E w ∩ (W ∪ ((Y \ T.1).erase y2))).card := by
    intro w hw y2 hy2
    let R6 := W ∪ ((Y \ T.1).erase y2)
    have hsub : nb E w \ (nb E w ∩ R6) ⊆ insert y2 T.1 := fun v hv => by
      obtain ⟨hve, hnot⟩ := mem_sdiff.mp hv
      have hnvR : v ∉ R6 := fun h => hnot (mem_inter.mpr ⟨hve, h⟩)
      have hvx0 : v ≠ x0 := fun e => hWY w (mem_filter.mp hw).1 (mem_nb.mpr (pair_comm w x0 ▸ e ▸ mem_nb.mp hve))
      have hvY : v ∈ Y := by
        by_contra hnvY
        exact hnvR (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hnvY]⟩))
      by_cases hvT : v ∈ T.1; exact mem_insert_of_mem hvT
      · by_cases hvy2 : v = y2; exact hvy2 ▸ mem_insert_self _ _
        · exact (hnvR (mem_union_right _ (mem_erase.mpr ⟨hvy2, mem_sdiff.mpr ⟨hvY, hvT⟩⟩))).elim
    have hle4 : (nb E w \ (nb E w ∩ R6)).card ≤ 4 :=
      (card_le_card hsub).trans (by rw [card_insert_of_notMem (mem_sdiff.mp hy2).2, hT3])
    have hsp := card_sdiff_add_card_inter (nb E w) R6
    have h6 : (nb E w).card = 6 := by rw [nb_card hrem2]; exact (mem_filter.mp hw).2
    have heq : nb E w \ (nb E w ∩ R6) = nb E w \ R6 := by ext v; simp [mem_sdiff, mem_inter]
    rw [heq] at hle4; change 2 ≤ (nb E w ∩ R6).card; omega
  -- Helper: from IsMaxMatchIn, U_W is independent in E and if y ∈ Y \ T.1, y ≠ y2, y ∉ cover M6 then y has no edge to U_W
  have hmax_ind : ∀ (y2 : V) (M6 : S),
      IsMaxMatchIn E (W ∪ ((Y \ T.1).erase y2)) M6 →
      ∀ u ∈ W \ M6.biUnion id, ∀ v ∈ W \ M6.biUnion id, ({u, v} : B) ∉ E := by
    intro y2 M6 hmax u hu v hv huv
    have heR : ({u, v} : B) ⊆ W ∪ ((Y \ T.1).erase y2) := fun z hz => by
      rcases (show z = u ∨ z = v by simpa using hz) with rfl | rfl
      · exact mem_union_left _ (mem_sdiff.mp hu).1
      · exact mem_union_left _ (mem_sdiff.mp hv).1
    exact hmax.2 _ huv heR (disjoint_left.mpr fun z hz1 hz2 => by
      rcases (show z = u ∨ z = v by simpa using hz1) with rfl | rfl
      · exact (mem_sdiff.mp hu).2 hz2
      · exact (mem_sdiff.mp hv).2 hz2)
  have hmax_y_no_W : ∀ (y2 : V) (M6 : S),
      IsMaxMatchIn E (W ∪ ((Y \ T.1).erase y2)) M6 →
      ∀ y ∈ (Y \ T.1).erase y2, y ∉ M6.biUnion id →
      ∀ u ∈ W \ M6.biUnion id, ({u, y} : B) ∉ E := by
    intro y2 M6 hmax y hy hyM u hu huy
    have heR : ({u, y} : B) ⊆ W ∪ ((Y \ T.1).erase y2) := fun z hz => by
      rcases (show z = u ∨ z = y by simpa using hz) with rfl | rfl
      · exact mem_union_left _ (mem_sdiff.mp hu).1
      · exact mem_union_right _ hy
    exact hmax.2 _ huy heR (disjoint_left.mpr fun z hz1 hz2 => by
      rcases (show z = u ∨ z = y by simpa using hz1) with rfl | rfl
      · exact (mem_sdiff.mp hu).2 hz2
      · exact hyM hz2)
  -- Split by S6W.card = 0, 1, 2
  have hcases : S6W.card = 0 ∨ S6W.card = 1 ∨ S6W.card = 2 := by omega
  rcases hcases with hS0 | hS1 | hS2
  · -- Case 0: S6W = ∅
    have hS6_emp : S6W = ∅ := card_eq_zero.mp hS0
    obtain ⟨y2, hy2, hy2_pref⟩ := hpick_y2_pref
    let R6 := W ∪ ((Y \ T.1).erase y2)
    obtain ⟨M6, _, hM6⟩ := extend_maximal_matching E hrem2 R6 ∅ ⟨empty_subset _, by simp, by simp⟩
    let E' := E \ insert ({x0, y1} : B) (insert ({x0, y2} : B) M6)
    have hE'2 : ∀ e ∈ E', e.card = 2 := fun e he => hrem2 e (mem_sdiff.mp he).1
    let UW := S5W \ M6.biUnion id
    let YX := Y5 \ ({y1, y2} ∪ M6.biUnion id)
    have hYX1 : YX.card ≤ 1 := hY_le1_of_pref y2 hy2 hy2_pref M6
    have hforZ : IsForestOn E' ((S6W ∪ UW) ∪ YX) := by
      rw [hS6_emp, empty_union]
      by_cases hYX_ne : YX.Nonempty
      · obtain ⟨ys, hys⟩ := hYX_ne
        have hYX_eq : YX = {ys} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hys) (by simp; exact hYX1)).symm
        refine forest_of_star hE'2 (c := ys) fun e heE' he2 => ?_
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE'2 e heE')
        have hab_in : a ∈ UW ∪ YX ∧ b ∈ UW ∪ YX := pair_mem_of_inter_card_two hab he2
        rcases mem_union.mp hab_in.1 with haU | haY <;> rcases mem_union.mp hab_in.2 with hbU | hbY
        · exact (hmax_ind y2 M6 hM6 a (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp haU).1).1, (mem_sdiff.mp haU).2⟩)
            b (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hbU).1).1, (mem_sdiff.mp hbU).2⟩) (mem_sdiff.mp heE').1).elim
        · rw [hYX_eq, mem_singleton] at hbY; simp [hbY]
        · rw [hYX_eq, mem_singleton] at haY; simp [haY]
        · rw [hYX_eq, mem_singleton] at haY hbY; exact (hab (haY.trans hbY.symm)).elim
      · rw [not_nonempty_iff_eq_empty.mp hYX_ne, union_empty]
        refine forest_of_star hE'2 (c := x0) fun e heE' he2 => ?_
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE'2 e heE')
        obtain ⟨haU, hbU⟩ := pair_mem_of_inter_card_two hab he2
        exact (hmax_ind y2 M6 hM6 a (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp haU).1).1, (mem_sdiff.mp haU).2⟩)
          b (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hbU).1).1, (mem_sdiff.mp hbU).2⟩) (mem_sdiff.mp heE').1).elim
    exact x0_full_close_of_good hM hc hA hrx0 hle6 hF3 hfull hi0F hT_blk hTY hy1T hy2 hM6.1 (by change S6W ⊆ M6.biUnion id; rw [hS6_emp]; exact empty_subset _) hYX1 hforZ
  · -- Case 1: S6W = {wa}
    obtain ⟨wa, hS6_eq⟩ := card_eq_one.mp hS1
    have hwaS : wa ∈ S6W := hS6_eq ▸ mem_singleton_self wa
    have hwaW : wa ∈ W := (mem_filter.mp hwaS).1
    let C := S5W.filter fun u => ({wa, u} : B) ∈ E
    -- Helper: if y2, M6 satisfy wa ∈ cover M6, IsMaxMatchIn, YX.card ≤ 1, AND (whenever YX = {ys} with ys ∈ T.1 and {wa, ys} ∉ E we have (C \ cover M6).card ≤ 1), close!
    have hclose1 : ∀ (y2 : V) (hy2 : y2 ∈ Y \ T.1) (M6 : S),
        IsMaxMatchIn E (W ∪ ((Y \ T.1).erase y2)) M6 →
        wa ∈ M6.biUnion id →
        (Y5 \ ({y1, y2} ∪ M6.biUnion id)).card ≤ 1 →
        (∀ ys ∈ Y5 \ ({y1, y2} ∪ M6.biUnion id), ys ∈ T.1 → ({wa, ys} : B) ∉ E → (C \ M6.biUnion id).card ≤ 1) →
        False := by
      intro y2 hy2 M6 hM6 hwa_cov hYX1 hC_le1
      let E' := E \ insert ({x0, y1} : B) (insert ({x0, y2} : B) M6)
      have hE'2 : ∀ e ∈ E', e.card = 2 := fun e he => hrem2 e (mem_sdiff.mp he).1
      let UW := S5W \ M6.biUnion id
      let YX := Y5 \ ({y1, y2} ∪ M6.biUnion id)
      have hUW_ind : ∀ u ∈ UW, ∀ v ∈ UW, ({u, v} : B) ∉ E' := fun u hu v hv he =>
        hmax_ind y2 M6 hM6 u (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hu).1).1, (mem_sdiff.mp hu).2⟩)
          v (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩) (mem_sdiff.mp he).1
      have hfor_wa_UW : IsForestOn E' (({wa} : B) ∪ UW) := by
        refine forest_of_star hE'2 (c := wa) fun e heE' he2 => ?_
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE'2 e heE')
        obtain ⟨ha', hb'⟩ := pair_mem_of_inter_card_two hab he2
        rcases mem_union.mp ha' with ha | ha <;>
        rcases mem_union.mp hb' with hb | hb
        · rw [mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim
        · rw [mem_singleton] at ha; simp [ha]
        · rw [mem_singleton] at hb; simp [hb]
        · exact (hUW_ind a ha b hb heE').elim
      have hforZ : IsForestOn E' ((S6W ∪ UW) ∪ YX) := by
        rw [hS6_eq]
        by_cases hYX_ne : YX.Nonempty
        · obtain ⟨ys, hys⟩ := hYX_ne
          have hYX_eq : YX = {ys} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hys) (by simp; exact hYX1)).symm
          have hys5 : ys ∈ Y5 := (mem_sdiff.mp hys).1
          rw [hYX_eq]
          by_cases hway : ({wa, ys} : B) ∈ E
          · have hZ_eq : (({wa} : B) ∪ UW) ∪ ({ys} : B) = ({wa, ys} : B) ∪ UW := by ext v; simp [or_comm, or_left_comm, or_assoc]
            rw [hZ_eq]
            refine forest_of_bipartite_deg_le1 hE'2 ?_ hUW_ind ?_
            · refine forest_of_star hE'2 (c := wa) fun e heE' he2 => ?_
              obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE'2 e heE')
              obtain ⟨ha, hb⟩ := pair_mem_of_inter_card_two hab he2
              rcases (show a = wa ∨ a = ys by simpa using ha) with ha' | ha'
              · simp [ha']
              · rcases (show b = wa ∨ b = ys by simpa using hb) with hb' | hb'
                · simp [hb']
                · exact (hab (ha'.trans hb'.symm)).elim
            · intro u hu
              by_contra! hgt1
              have hne_way : wa ≠ ys := fun e => hWY wa hwaW (e ▸ (mem_filter.mp hys5).1)
              have heq2 : nb E' u ∩ ({wa, ys} : B) = {wa, ys} := eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hne_way]; omega)
              have hwa_u : ({wa, u} : B) ∈ E := pair_comm u wa ▸ (mem_sdiff.mp (mem_nb.mp (mem_inter.mp (heq2 ▸ (show wa ∈ ({wa, ys} : B) by simp))).1)).1
              have hu_ys : ({u, ys} : B) ∈ E := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp (heq2 ▸ (show ys ∈ ({wa, ys} : B) by simp))).1)).1
              exact hno_tri_s6_s5_ys wa hwaS u (mem_sdiff.mp hu).1 ys hys5 hway hwa_u hu_ys
          · by_cases hysT : ys ∈ T.1
            · have hC1 := hC_le1 ys hys hysT hway
              have hZ_eq : (({wa} : B) ∪ UW) ∪ ({ys} : B) = insert wa (({ys} : B) ∪ UW) := by ext v; simp [or_comm, or_left_comm, or_assoc]
              rw [hZ_eq]
              refine forest_insert_deg_le1 hE'2 ?_ ?_
              · refine forest_of_star hE'2 (c := ys) fun e heE' he2 => ?_
                obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE'2 e heE')
                obtain ⟨ha', hb'⟩ := pair_mem_of_inter_card_two hab he2
                rcases mem_union.mp ha' with ha | ha <;>
                rcases mem_union.mp hb' with hb | hb
                · rw [mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim
                · rw [mem_singleton] at ha; simp [ha]
                · rw [mem_singleton] at hb; simp [hb]
                · exact (hUW_ind a ha b hb heE').elim
              · have hsub : nb E' wa ∩ (({ys} : B) ∪ UW) ⊆ C \ M6.biUnion id := fun v hv => by
                  have hveE := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1
                  rcases mem_union.mp (mem_inter.mp hv).2 with hvy | hvU
                  · exact (hway (mem_singleton.mp hvy ▸ hveE)).elim
                  · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hvU).1, hveE⟩, (mem_sdiff.mp hvU).2⟩
                exact (card_le_card hsub).trans hC1
            · have hZ_eq : (({wa} : B) ∪ UW) ∪ ({ys} : B) = insert ys (({wa} : B) ∪ UW) := by ext v; simp [or_comm, or_left_comm, or_assoc]
              rw [hZ_eq]
              refine forest_insert_deg_le1 hE'2 hfor_wa_UW ?_
              have hemp : nb E' ys ∩ (({wa} : B) ∪ UW) = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hveE := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1
                rcases mem_union.mp (mem_inter.mp hv).2 with hva | hvU
                · exact hway (pair_comm ys wa ▸ mem_singleton.mp hva ▸ hveE)
                · have hys_not12 : ys ∉ ({y1, y2} : B) := fun h => (mem_sdiff.mp hys).2 (mem_union_left _ h)
                  have hys_notM : ys ∉ M6.biUnion id := fun h => (mem_sdiff.mp hys).2 (mem_union_right _ h)
                  have hys_er : ys ∈ (Y \ T.1).erase y2 := mem_erase.mpr ⟨fun e => hys_not12 (by simp [e]), mem_sdiff.mpr ⟨(mem_filter.mp hys5).1, hysT⟩⟩
                  exact hmax_y_no_W y2 M6 hM6 ys hys_er hys_notM v
                    (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hvU).1).1, (mem_sdiff.mp hvU).2⟩) (pair_comm ys v ▸ hveE)
              rw [hemp]; simp
        · rw [not_nonempty_iff_eq_empty.mp hYX_ne, union_empty]; exact hfor_wa_UW
      exact x0_full_close_of_good hM hc hA hrx0 hle6 hF3 hfull hi0F hT_blk hTY hy1T hy2 hM6.1
        (by change S6W ⊆ M6.biUnion id; rw [hS6_eq]; exact singleton_subset_iff.mpr hwa_cov) hYX1 hforZ
    -- Now choose (y2, M0) depending on C.card and ((Y \ T.1) ∩ Y5).Nonempty!
    by_cases hC_le2 : C.card ≤ 2
    · obtain ⟨y2, hy2, hy2_pref⟩ := hpick_y2_pref
      let R6 := W ∪ ((Y \ T.1).erase y2)
      by_cases hCne : C.Nonempty
      · obtain ⟨u1, hu1C⟩ := hCne
        have he_a1 : ({wa, u1} : B) ∈ E := (mem_filter.mp hu1C).2
        have hM0 : IsMatchIn E R6 {({wa, u1} : B)} := by
          refine ⟨singleton_subset_iff.mpr he_a1, fun e he => ?_, fun e he f hf hne => (hne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim⟩
          rw [mem_singleton.mp he]; intro z hz
          rcases (show z = wa ∨ z = u1 by simpa using hz) with rfl | rfl
          · exact mem_union_left _ hwaW
          · exact mem_union_left _ (mem_filter.mp (mem_filter.mp hu1C).1).1
        obtain ⟨M6, hM0sub, hM6⟩ := extend_maximal_matching E hrem2 R6 {({wa, u1} : B)} hM0
        have he_in : ({wa, u1} : B) ∈ M6 := hM0sub (mem_singleton_self _)
        have hwa_cov : wa ∈ M6.biUnion id := mem_biUnion.mpr ⟨_, he_in, by simp⟩
        have hu1_cov : u1 ∈ M6.biUnion id := mem_biUnion.mpr ⟨_, he_in, by simp⟩
        exact hclose1 y2 hy2 M6 hM6 hwa_cov (hY_le1_of_pref y2 hy2 hy2_pref M6) fun _ _ _ _ => by
          have hsub : C \ M6.biUnion id ⊆ C.erase u1 := fun v hv => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ hu1_cov), (mem_sdiff.mp hv).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hu1C] at this; omega
      · have hC_emp : C = ∅ := not_nonempty_iff_eq_empty.mp hCne
        obtain ⟨va, hva⟩ := card_pos.mp (by have := hnb_R6_ge2 wa hwaS y2 hy2; change 0 < (nb E wa ∩ (W ∪ ((Y \ T.1).erase y2))).card; omega)
        have he_av : ({wa, va} : B) ∈ E := mem_nb.mp (mem_inter.mp hva).1
        have hM0 : IsMatchIn E R6 {({wa, va} : B)} := by
          refine ⟨singleton_subset_iff.mpr he_av, fun e he => ?_, fun e he f hf hne => (hne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim⟩
          rw [mem_singleton.mp he]; intro z hz
          rcases (show z = wa ∨ z = va by simpa using hz) with rfl | rfl
          · exact mem_union_left _ hwaW
          · exact (mem_inter.mp hva).2
        obtain ⟨M6, hM0sub, hM6⟩ := extend_maximal_matching E hrem2 R6 {({wa, va} : B)} hM0
        have hwa_cov : wa ∈ M6.biUnion id := mem_biUnion.mpr ⟨_, hM0sub (mem_singleton_self _), by simp⟩
        exact hclose1 y2 hy2 M6 hM6 hwa_cov (hY_le1_of_pref y2 hy2 hy2_pref M6) fun _ _ _ _ => by rw [hC_emp]; simp
    · -- C.card = 3 (so C = W.erase wa = S5W)
      have hC_sub : C ⊆ W.erase wa := fun u hu => mem_erase.mpr ⟨fun e =>
        not_self_nb wa (mem_nb.mpr (mem_sdiff.mp (e ▸ (mem_filter.mp hu).2)).1), (mem_filter.mp (mem_filter.mp hu).1).1⟩
      have hC_eq : C = W.erase wa := eq_of_subset_of_card_le hC_sub (by rw [card_erase_of_mem hwaW, hW4]; omega)
      have hC3 : C.card = 3 := by rw [hC_eq, card_erase_of_mem hwaW, hW4]
      by_cases hYT5 : ((Y \ T.1) ∩ Y5).Nonempty
      · -- (Y \ T.1) ∩ Y5 nonempty ⇒ T.1 ∩ Y5 has ≤ 1 vertex, so after picking y1 ∈ T.1 ∩ Y5 and y2 ∈ (Y \ T.1) ∩ Y5, YX ∩ T.1 = ∅!
        obtain ⟨y2, hy2_in⟩ := hYT5
        have hy2 : y2 ∈ Y \ T.1 := (mem_inter.mp hy2_in).1
        have hy2_5 : y2 ∈ Y5 := (mem_inter.mp hy2_in).2
        let R6 := W ∪ ((Y \ T.1).erase y2)
        obtain ⟨u1, hu1C⟩ := card_pos.mp (by omega : 0 < C.card)
        have he_a1 : ({wa, u1} : B) ∈ E := (mem_filter.mp hu1C).2
        have hM0 : IsMatchIn E R6 {({wa, u1} : B)} := by
          refine ⟨singleton_subset_iff.mpr he_a1, fun e he => ?_, fun e he f hf hne => (hne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim⟩
          rw [mem_singleton.mp he]; intro z hz
          rcases (show z = wa ∨ z = u1 by simpa using hz) with rfl | rfl
          · exact mem_union_left _ hwaW
          · exact mem_union_left _ (mem_filter.mp (mem_filter.mp hu1C).1).1
        obtain ⟨M6, hM0sub, hM6⟩ := extend_maximal_matching E hrem2 R6 {({wa, u1} : B)} hM0
        have hwa_cov : wa ∈ M6.biUnion id := mem_biUnion.mpr ⟨_, hM0sub (mem_singleton_self _), by simp⟩
        exact hclose1 y2 hy2 M6 hM6 hwa_cov (hY_le1_of_pref y2 hy2 (fun _ => hy2_5) M6) fun ys hys hysT _ => by
          exfalso
          have hys5 : ys ∈ Y5 := (mem_sdiff.mp hys).1
          have hy1_5 : y1 ∈ Y5 := hy1_pref ⟨ys, mem_inter.mpr ⟨hysT, hys5⟩⟩
          have hys_ne1 : ys ≠ y1 := fun e => (mem_sdiff.mp hys).2 (mem_union_left _ (by simp [e]))
          have hys_ne2 : ys ≠ y2 := fun e => (mem_sdiff.mp hys).2 (mem_union_left _ (by simp [e]))
          have hy12 : y1 ≠ y2 := fun e => (mem_sdiff.mp hy2).2 (e ▸ hy1T)
          have hsub3 : ({y1, y2, ys} : B) ⊆ Y5 := fun v hv => by
            rcases (show v = y1 ∨ v = y2 ∨ v = ys by simpa using hv) with rfl | rfl | rfl <;> assumption
          have hle := card_le_card hsub3
          rw [card_insert_of_notMem (by simp [hy12, hys_ne1.symm]), card_pair hys_ne2.symm] at hle; omega
      · -- (Y \ T.1) ∩ Y5 = ∅: free choice of y2 ∈ Y \ T.1!
        by_cases hex_edgeC : ∃ a ∈ C, ∃ b ∈ C, ({a, b} : B) ∈ E
        · obtain ⟨a, haC, b, hbC, he_ab⟩ := hex_edgeC
          have hab : a ≠ b := mem_pair_ne (mem_sdiff.mp he_ab).1
          obtain ⟨c', hc'_er⟩ := card_pos.mp (show 0 < ((C.erase a).erase b).card by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbC⟩), card_erase_of_mem haC, hC3]; omega)
          have hc'C := (mem_erase.mp (mem_erase.mp hc'_er).2).2
          have hc'a := (mem_erase.mp (mem_erase.mp hc'_er).2).1
          have hc'b := (mem_erase.mp hc'_er).1
          have hwa_a : wa ≠ a := (mem_erase.mp (hC_eq ▸ haC)).1.symm
          have hwa_b : wa ≠ b := (mem_erase.mp (hC_eq ▸ hbC)).1.symm
          obtain ⟨y2, hy2, hy2_pref⟩ := hpick_y2_pref
          let R6 := W ∪ ((Y \ T.1).erase y2)
          have hdisj_m : Disjoint ({wa, c'} : B) ({a, b} : B) := disjoint_left.mpr fun z h1 h2 => by
            rcases (show z = wa ∨ z = c' by simpa using h1) with rfl | rfl <;>
            rcases (show z = a ∨ z = b by simpa using h2) with h | h
            · exact hwa_a h
            · exact hwa_b h
            · exact hc'a h
            · exact hc'b h
          have hM0 : IsMatchIn E R6 {({wa, c'} : B), ({a, b} : B)} := by
            refine ⟨fun e he => ?_, fun e he => ?_, fun e he f hf hne => ?_⟩
            · rcases (show e = {wa, c'} ∨ e = {a, b} by simpa using he) with rfl | rfl
              · exact (mem_filter.mp hc'C).2
              · exact he_ab
            · rcases (show e = {wa, c'} ∨ e = {a, b} by simpa using he) with rfl | rfl <;> intro z hz
              · rcases (show z = wa ∨ z = c' by simpa using hz) with rfl | rfl
                · exact mem_union_left _ hwaW
                · exact mem_union_left _ (mem_filter.mp (mem_filter.mp hc'C).1).1
              · rcases (show z = a ∨ z = b by simpa using hz) with rfl | rfl
                · exact mem_union_left _ (mem_filter.mp (mem_filter.mp haC).1).1
                · exact mem_union_left _ (mem_filter.mp (mem_filter.mp hbC).1).1
            · rcases (show e = {wa, c'} ∨ e = {a, b} by simpa using he) with rfl | rfl <;>
              rcases (show f = {wa, c'} ∨ f = {a, b} by simpa using hf) with rfl | rfl
              · exact (hne rfl).elim
              · exact hdisj_m
              · exact hdisj_m.symm
              · exact (hne rfl).elim
          obtain ⟨M6, hM0sub, hM6⟩ := extend_maximal_matching E hrem2 R6 _ hM0
          have hwa_cov : wa ∈ M6.biUnion id := mem_biUnion.mpr ⟨({wa, c'} : B), hM0sub (by simp), by simp⟩
          exact hclose1 y2 hy2 M6 hM6 hwa_cov (hY_le1_of_pref y2 hy2 hy2_pref M6) fun _ _ _ _ => by
            have hemp : C \ M6.biUnion id = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              have hvC := (mem_sdiff.mp hv).1
              have hC_eq3 : C = {a, b, c'} := (eq_of_subset_of_card_le (fun z hz => by
                rcases (show z = a ∨ z = b ∨ z = c' by simpa using hz) with rfl | rfl | rfl <;> assumption)
                (by rw [card_insert_of_notMem (by simp [hab, hc'a.symm]), card_pair hc'b.symm, hC3])).symm
              rw [hC_eq3] at hvC
              rcases (show v = a ∨ v = b ∨ v = c' by simpa using hvC) with hv1 | hv2 | hv3
              · exact (mem_sdiff.mp hv).2 (hv1 ▸ mem_biUnion.mpr ⟨({a, b} : B), hM0sub (by simp), by simp⟩)
              · exact (mem_sdiff.mp hv).2 (hv2 ▸ mem_biUnion.mpr ⟨({a, b} : B), hM0sub (by simp), by simp⟩)
              · exact (mem_sdiff.mp hv).2 (hv3 ▸ mem_biUnion.mpr ⟨({wa, c'} : B), hM0sub (by simp), by simp⟩)
            rw [hemp]; simp
        · -- C is independent in E! So every u ∈ C has nb E u ∩ W = {wa}, hence |nb E u ∩ (Y \ T.1)| ≥ 1!
          push Not at hex_edgeC
          obtain ⟨u1, hu1C⟩ := card_pos.mp (by omega : 0 < C.card)
          obtain ⟨u2, hu2_er⟩ := card_pos.mp (show 0 < (C.erase u1).card by rw [card_erase_of_mem hu1C, hC3]; omega)
          have hu2C := (mem_erase.mp hu2_er).2; have hu21 := (mem_erase.mp hu2_er).1
          have hu2W := (mem_filter.mp (mem_filter.mp hu2C).1).1
          have hnb_u2_sub : nb E u2 \ (nb E u2 ∩ (Y \ T.1)) ⊆ insert wa T.1 := fun v hv => by
            obtain ⟨hve, hnot⟩ := mem_sdiff.mp hv
            have hvu2 : v ≠ u2 := fun e => not_self_nb u2 (mem_nb.mpr (mem_sdiff.mp (e ▸ mem_nb.mp hve)).1)
            have hvx0 : v ≠ x0 := fun e => hWY u2 hu2W (mem_nb.mpr (pair_comm u2 x0 ▸ e ▸ mem_nb.mp hve))
            by_cases hvY : v ∈ Y
            · by_cases hvT : v ∈ T.1; exact mem_insert_of_mem hvT
              · exact (hnot (mem_inter.mpr ⟨hve, mem_sdiff.mpr ⟨hvY, hvT⟩⟩)).elim
            · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
              by_cases hvwa : v = wa; exact hvwa ▸ mem_insert_self _ _
              · have hvC : v ∈ C := hC_eq.symm ▸ mem_erase.mpr ⟨hvwa, hvW⟩
                exact (hex_edgeC u2 hu2C v hvC (mem_nb.mp hve)).elim
          have hpos_v2 : 0 < (nb E u2 ∩ (Y \ T.1)).card := by
            have hle4 : (nb E u2 \ (nb E u2 ∩ (Y \ T.1))).card ≤ 4 :=
              (card_le_card hnb_u2_sub).trans (by rw [card_insert_of_notMem (fun h => hWY wa hwaW (hTY h)), hT3])
            have hsp := card_sdiff_add_card_inter (nb E u2) (Y \ T.1)
            have h5 : (nb E u2).card = 5 := by rw [nb_card hrem2]; exact (mem_filter.mp (mem_filter.mp hu2C).1).2
            have heq : nb E u2 \ (nb E u2 ∩ (Y \ T.1)) = nb E u2 \ (Y \ T.1) := by ext v; simp [mem_sdiff, mem_inter]
            rw [heq] at hle4; omega
          obtain ⟨v2, hv2⟩ := card_pos.mp hpos_v2
          have hv2YT : v2 ∈ Y \ T.1 := (mem_inter.mp hv2).2
          have he_u2v2 : ({u2, v2} : B) ∈ E := mem_nb.mp (mem_inter.mp hv2).1
          obtain ⟨y2, hy2_er⟩ := card_pos.mp (show 0 < ((Y \ T.1).erase v2).card by rw [card_erase_of_mem hv2YT, hYT4]; omega)
          have hy2 : y2 ∈ Y \ T.1 := (mem_erase.mp hy2_er).2
          have hv2_ne_y2 : v2 ≠ y2 := (mem_erase.mp hy2_er).1.symm
          let R6 := W ∪ ((Y \ T.1).erase y2)
          have hwa_u2 : wa ≠ u2 := (mem_erase.mp (hC_eq ▸ hu2C)).1.symm
          have hdisj_m : Disjoint ({wa, u1} : B) ({u2, v2} : B) := disjoint_left.mpr fun z h1 h2 => by
            rcases (show z = wa ∨ z = u1 by simpa using h1) with h1' | h1' <;>
            rcases (show z = u2 ∨ z = v2 by simpa using h2) with h2' | h2'
            · exact hwa_u2 (h1'.symm.trans h2')
            · exact hWY wa hwaW ((h1'.symm.trans h2') ▸ (mem_sdiff.mp hv2YT).1)
            · exact hu21 (h2'.symm.trans h1')
            · exact hWY u1 (mem_filter.mp (mem_filter.mp hu1C).1).1 ((h1'.symm.trans h2') ▸ (mem_sdiff.mp hv2YT).1)
          have hM0 : IsMatchIn E R6 {({wa, u1} : B), ({u2, v2} : B)} := by
            refine ⟨fun e he => ?_, fun e he => ?_, fun e he f hf hne => ?_⟩
            · rcases (show e = {wa, u1} ∨ e = {u2, v2} by simpa using he) with rfl | rfl
              · exact (mem_filter.mp hu1C).2
              · exact he_u2v2
            · rcases (show e = {wa, u1} ∨ e = {u2, v2} by simpa using he) with rfl | rfl <;> intro z hz
              · rcases (show z = wa ∨ z = u1 by simpa using hz) with rfl | rfl
                · exact mem_union_left _ hwaW
                · exact mem_union_left _ (mem_filter.mp (mem_filter.mp hu1C).1).1
              · rcases (show z = u2 ∨ z = v2 by simpa using hz) with rfl | rfl
                · exact mem_union_left _ hu2W
                · exact mem_union_right _ (mem_erase.mpr ⟨hv2_ne_y2, hv2YT⟩)
            · rcases (show e = {wa, u1} ∨ e = {u2, v2} by simpa using he) with rfl | rfl <;>
              rcases (show f = {wa, u1} ∨ f = {u2, v2} by simpa using hf) with rfl | rfl
              · exact (hne rfl).elim
              · exact hdisj_m
              · exact hdisj_m.symm
              · exact (hne rfl).elim
          obtain ⟨M6, hM0sub, hM6⟩ := extend_maximal_matching E hrem2 R6 _ hM0
          have hwa_cov : wa ∈ M6.biUnion id := mem_biUnion.mpr ⟨({wa, u1} : B), hM0sub (by simp), by simp⟩
          have hu1_cov : u1 ∈ M6.biUnion id := mem_biUnion.mpr ⟨({wa, u1} : B), hM0sub (by simp), by simp⟩
          have hu2_cov : u2 ∈ M6.biUnion id := mem_biUnion.mpr ⟨({u2, v2} : B), hM0sub (by simp), by simp⟩
          exact hclose1 y2 hy2 M6 hM6 hwa_cov (hY_le1_of_pref y2 hy2 (fun h => (hYT5 h).elim) M6) fun _ _ _ _ => by
            have hsub : C \ M6.biUnion id ⊆ (C.erase u1).erase u2 := fun v hv =>
              mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ hu2_cov),
                mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ hu1_cov), (mem_sdiff.mp hv).1⟩⟩
            have := card_le_card hsub
            rw [card_erase_of_mem (mem_erase.mpr ⟨hu21, hu2C⟩), card_erase_of_mem hu1C, hC3] at this; omega
  · exact x0_full_absorb_case2 hL hM hx0_pd huniq hc hpos hcsz3 hA hmin hle6 hrx0 hfull hS2

lemma close_nonpaired_export :
    ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∃ x : Point, pairDegree M x = 9 ∧ ∀ v : Point, v ≠ x → pairDegree M v ≤ 8) →
    (∃ c : large M → Fin 6, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) →
    ¬ (∃ c : large M → Fin 6, (∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) ∧
      ∀ i : Fin 6, ((large M).attach.filter fun a => c a = i).card ≤ 2) →
    (∃ c : large L → Fin 7, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) →
    (QuadFrame L → QuadCore L M →
      ∀ (x0 : Point), pairDegree M x0 = 9 → (∀ v : Point, v ≠ x0 → pairDegree M v ≤ 8) →
      ¬ (∃ c : large M → Fin 6, (∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) ∧
        ∀ i : Fin 6, ((large M).attach.filter fun a => c a = i).card ≤ 2) →
      ∀ (c : large M → Fin 6), (∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → c a ≠ c b) →
        (∀ c' : large M → Fin 6, (∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → c' a ≠ c' b) →
          (∑ i : Fin 6, ((large M).attach.filter fun a => c a = i).card * ((large M).attach.filter fun a => c a = i).card) ≤
          (∑ i : Fin 6, ((large M).attach.filter fun a => c' a = i).card * ((large M).attach.filter fun a => c' a = i).card)) →
        (∀ i : Fin 6, ((large M).attach.filter fun a => c a = i).card ≤ 3) →
      ∀ (A : Finset (Block × Fin 6)),
        ((∀ p ∈ A, p.1 ∈ (M.filter fun e => e.card = 2) ∧ ∀ T : large M, c T = p.2 → Disjoint T.1 p.1) ∧
         (∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))) →
        (∀ D : Finset (Block × Fin 6),
          ((∀ p ∈ D, p.1 ∈ (M.filter fun e => e.card = 2) ∧ ∀ T : large M, c T = p.2 → Disjoint T.1 p.1) ∧
           (∀ p ∈ D, ∀ q ∈ D, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))) →
          (∑ v : Point, (((M.filter fun e => e.card = 2) \ A.image Prod.fst).filter fun e => v ∈ e).card *
            (((M.filter fun e => e.card = 2) \ A.image Prod.fst).filter fun e => v ∈ e).card) ≤
          (∑ v : Point, (((M.filter fun e => e.card = 2) \ D.image Prod.fst).filter fun e => v ∈ e).card *
            (((M.filter fun e => e.card = 2) \ D.image Prod.fst).filter fun e => v ∈ e).card)) →
      ∀ v : Point, v ≠ x0 → (((M.filter fun e => e.card = 2) \ A.image Prod.fst).filter fun e => v ∈ e).card ≤ 6) →
    ∃ p : M → Fin 12, ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → p a ≠ p b := by
  intro L M hL hM ⟨x0, hx0, huniq⟩ h6 hnp _h7 hRdeg
  exfalso
  have hpd_eq : ∀ u : V, pd M u = pairDegree M u := fun u => by
    simp only [pd, PairDegree, Pairs, pairDegree, filter_filter]
  have hx0' : pd M x0 = 9 := (hpd_eq x0).trans hx0
  have huniq' : ∀ u : V, u ≠ x0 → pd M u ≤ 8 := fun u hu => (hpd_eq u).symm ▸ huniq u hu
  obtain ⟨c, hc, hbal⟩ := exists_balanced_paint h6
  by_cases hge4 : ∃ i0 : I, 4 ≤ csz c i0
  · obtain ⟨i0, hi0⟩ := hge4
    exact close_of_csz_ge_four hL hM hx0' huniq' hc hbal hi0
  · push Not at hge4
    have hcsz3 : ∀ i : I, csz c i ≤ 3 := fun i => by have := hge4 i; omega
    have hex_ge3 : ∃ i0 : I, 3 ≤ csz c i0 := by
      by_contra! hle2
      exact hnp ⟨c, hc, fun i => by have := hle2 i; change csz c i ≤ 2; omega⟩
    obtain ⟨i0_3, hi0_3⟩ := hex_ge3
    have hpos : ∀ i : I, 1 ≤ csz c i := fun i => csz_pos_of_exists_ge2 hc hbal (i₀ := i0_3) (by omega) i
    obtain ⟨A, hA, hmin, hmax0⟩ := exists_min_phi_max_rdeg c x0
    have hH1_all : ∀ D, Valid c D → (∀ D', Valid c D' → phi M D ≤ phi M D') → ∀ v, v ≠ x0 → rdeg M D v ≤ 6 :=
      fun D hD hDmin v hv => hRdeg hL hM x0 hx0 huniq hnp c hc hbal hcsz3 D hD hDmin v hv
    have hle6_A : ∀ v, v ≠ x0 → rdeg M A v ≤ 6 := hH1_all A hA hmin
    have hrx0_le7 : rdeg M A x0 ≤ 7 := rdeg_le_seven_all_gen hL hM hx0' huniq' hc hpos hA hmin x0
    by_cases hrx0_le6 : rdeg M A x0 ≤ 6
    · refine close_of_le_six hM hx0' huniq' hc hA hmin hmax0 fun D hD hphi v => ?_
      by_cases hv : v = x0
      · rw [hv]; exact (hmax0 D hD hphi).trans hrx0_le6
      · exact hH1_all D hD (fun D' hD' => hphi ▸ hmin D' hD') v hv
    · have hrx0_7 : rdeg M A x0 = 7 := by omega
      have hfull := x0_full_cov hA hmin hH1_all hrx0_7
      exact x0_full_absorb hL hM hx0' huniq' hc hpos hcsz3 hA hmin hle6_A hrx0_7 hfull

end E19H4H3H2NonPaired6

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 :=
  E19H4H3H2NonPaired6.close_nonpaired_export

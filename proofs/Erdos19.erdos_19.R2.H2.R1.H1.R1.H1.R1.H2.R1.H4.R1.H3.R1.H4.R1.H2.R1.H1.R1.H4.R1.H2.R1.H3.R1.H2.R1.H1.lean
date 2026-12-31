import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-! Unique degree-nine vertex with non-paired six-coloring: balanced coloring, degree bounds, and absorption. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.noAbsorption CanAbsorb
  QuadFrame.linear QuadFrame.maxSize QuadFrame.budget QuadFrame.hasQuad QuadFrame.minSize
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
  have hsum_main : (∑ z ∈ Z, (nb E z ∩ Y).card) + (∑ y ∈ Y, by_ y) ≤ 14 + P.card := by
    rw [double_count_nb E Z Y, hay_sum, ← sum_add_distrib]
    calc ∑ y ∈ Y, ((nb E y ∩ Z).card + by_ y)
        ≤ ∑ y ∈ Y, (2 + ay y) := sum_le_sum fun y hy => (hy_bound y hy).1
      _ = 14 + ∑ y ∈ Y, ay y := by rw [sum_add_distrib, sum_const, smul_eq_mul, hY7]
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
  ·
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
      ·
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
        ·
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
        ·
          have hdx3 : (nb E x0 ∩ Z).card = 3 := by omega
          have hnb_eq : nb E x0 ∩ Z = Z.erase x0 := eq_of_subset_of_card_le
            (fun v hv => mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩)
            (by rw [card_erase_of_mem hx0Z, hZ4, hdx3])
          by_cases hP9 : P.card = 9
          ·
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
          ·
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
  ·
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

private lemma pairs_in_Y_le_of_mass {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (H : Finset ↑(Triples M)) (Y : B) :
    ((Pairs M).filter fun e => e ⊆ Y).card + ∑ b ∈ H, (b.1 ∩ Y).card.choose 2 ≤ Y.card.choose 2 := by
  let PY := (Pairs M).filter fun e => e ⊆ Y
  let HT := H.image Subtype.val
  have hdisj : Disjoint PY HT := by
    rw [disjoint_left]; intro e heP heH
    obtain ⟨t, _, ht⟩ := mem_image.mp heH
    have h2 : e.card = 2 := pair2 (mem_filter.mp heP).1
    have h3 : 3 ≤ t.1.card := (mem_filter.mp t.2).2
    rw [ht] at h3; omega
  have hlin : Linear (PY ∪ HT) := fun a ha b hb hab => by
    have hsub : PY ∪ HT ⊆ M := fun e he => by
      rcases mem_union.mp he with heP | heH
      · exact (mem_filter.mp (mem_filter.mp heP).1).1
      · obtain ⟨t, _, rfl⟩ := mem_image.mp heH; exact (mem_filter.mp t.2).1
    exact QuadFrame.linear hL a (QuadCore.subset hM (hsub ha)) b (QuadCore.subset hM (hsub hb)) hab
  have hmass := sum_choose_two_inter_le hlin Y
  rw [sum_union hdisj] at hmass
  have hPY : ∑ e ∈ PY, (e ∩ Y).card.choose 2 = PY.card := by
    calc ∑ e ∈ PY, (e ∩ Y).card.choose 2
        = ∑ _e ∈ PY, 1 := sum_congr rfl fun e he => by
            rw [inter_eq_left.mpr (mem_filter.mp he).2, pair2 (mem_filter.mp he).1]; decide
      _ = PY.card := by simp
  have hHT : ∑ b ∈ HT, (b ∩ Y).card.choose 2 = ∑ b ∈ H, (b.1 ∩ Y).card.choose 2 :=
    sum_image fun a _ b _ h => Subtype.ext h
  rw [hPY, hHT] at hmass
  exact hmass

private lemma color_cover_Y_bound {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (col : I) (Y S₂ Bok : B) (hS₂Y : S₂ ⊆ Y)
    (hS₂_col : ∀ y ∈ S₂, col ∈ used c A y)
    (hBok_ext : ∀ p ∈ A, p.2 = col → ∀ y ∈ p.1, y ∈ Y → ∀ v ∈ p.1, v ≠ y → v ∉ Y → v ∈ Bok) :
    S₂.card ≤ (Y ∩ cover c col).card + 2 * ((Pairs M).filter fun e => e ⊆ Y).card + Bok.card := by
  let PY := (Pairs M).filter fun e => e ⊆ Y
  let Rem := S₂ \ cover c col
  let RemExt := Rem.filter fun y => ∃ p ∈ A, p.2 = col ∧ y ∈ p.1 ∧ ∃ v ∈ p.1, v ≠ y ∧ v ∉ Y
  let RemIn := Rem \ RemExt
  have hrem_pair (y : V) (hy : y ∈ Rem) : ∃ p ∈ A, p.2 = col ∧ y ∈ p.1 := by
    obtain ⟨hyS, hyNot⟩ := mem_sdiff.mp hy
    rcases mem_union.mp (hS₂_col y hyS) with ht | hp
    · exact (hyNot (mem_cover_iff.mpr ht)).elim
    · obtain ⟨p, hpA, hyp, hpc⟩ := mem_pc.mp hp
      exact ⟨p, hpA, hpc, hyp⟩
  have hExt_le : RemExt.card ≤ Bok.card := by
    have hmatch (y : V) (hy : y ∈ RemExt) : ∃ v ∈ Bok, (({y, v} : B), col) ∈ A := by
      obtain ⟨hyR, p, hpA, hpc, hyp, v, hvp, hvy, hvY⟩ := mem_filter.mp hy
      have hyY : y ∈ Y := hS₂Y (mem_sdiff.mp hyR).1
      have hpe : p.1 = {y, v} := by
        obtain ⟨w, hwy, hw⟩ := ends (pair2 (hA.1 p hpA).1) hyp
        rw [hw] at hvp
        have hvw : v = w := (show v = y ∨ v = w by simpa using hvp).resolve_left hvy
        rw [hw, hvw]
      refine ⟨v, hBok_ext p hpA hpc y hyp hyY v hvp hvy hvY, ?_⟩
      rcases p with ⟨p1, p2⟩; dsimp only at hpe hpc; rw [← hpe, ← hpc]; exact hpA
    choose f hfBok hfA using hmatch
    refine card_le_card_of_injOn (fun y => if h : y ∈ RemExt then f y h else 0) ?_ ?_
    · intro y hy; have hy' : y ∈ RemExt := mem_coe.mp hy; simp only [hy', dite_true]; exact hfBok y hy'
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁ ∈ RemExt := mem_coe.mp hy₁; have h2 : y₂ ∈ RemExt := mem_coe.mp hy₂
      simp only [h1, h2, dite_true] at heq
      by_contra hne
      have hpne : (({y₁, f y₁ h1} : B), col) ≠ (({y₂, f y₂ h2} : B), col) := fun e => by
        have hfeq : ({y₁, f y₁ h1} : B) = {y₂, f y₂ h2} := congrArg Prod.fst e
        have h1m : y₁ ∈ ({y₂, f y₂ h2} : B) := hfeq ▸ by simp
        rcases (show y₁ = y₂ ∨ y₁ = f y₂ h2 by simpa using h1m) with h | h
        · exact hne h
        · have hy₁Y : y₁ ∈ Y := hS₂Y (mem_sdiff.mp (mem_filter.mp h1).1).1
          have hfv : f y₂ h2 ∉ Y := by
            obtain ⟨_, p, hpA, hpc, hyp, v, hvp, hvy, hvY⟩ := mem_filter.mp h2
            have hpeq : (({y₂, f y₂ h2} : B), col) = p := by
              by_contra hpn; exact disjoint_left.mp ((hA.2 _ (hfA y₂ h2) p hpA hpn).2 hpc.symm) (by simp) hyp
            have hfv_in : f y₂ h2 ∈ p.1 := hpeq ▸ by simp
            have hne2 : f y₂ h2 ≠ y₂ := fun e2 => by
              have h2c : ({y₂, f y₂ h2} : B).card = 2 := pair2 (hA.1 _ (hfA y₂ h2)).1
              rw [e2] at h2c; simp at h2c
            have hpe : p.1 = {y₂, v} := by
              obtain ⟨w, hwy, hw⟩ := ends (pair2 (hA.1 p hpA).1) hyp
              rw [hw] at hvp
              have hvw : v = w := (show v = y₂ ∨ v = w by simpa using hvp).resolve_left hvy
              rw [hw, hvw]
            rw [hpe] at hfv_in
            have heqv : f y₂ h2 = v := (show f y₂ h2 = y₂ ∨ f y₂ h2 = v by simpa using hfv_in).resolve_left hne2
            exact heqv ▸ hvY
          exact hfv (h ▸ hy₁Y)
      exact disjoint_left.mp ((hA.2 _ (hfA y₁ h1) _ (hfA y₂ h2) hpne).2 rfl)
        (show f y₁ h1 ∈ ({y₁, f y₁ h1} : B) by simp) (by rw [heq]; simp)
  have hIn_le : RemIn.card ≤ 2 * PY.card := by
    have hsub : RemIn ⊆ PY.biUnion id := fun y hy => by
      obtain ⟨p, hpA, hpc, hyp⟩ := hrem_pair y (mem_sdiff.mp hy).1
      have hpY : p.1 ⊆ Y := fun w hw => by
        by_cases hwy : w = y
        · exact hwy ▸ hS₂Y (mem_sdiff.mp (mem_sdiff.mp hy).1).1
        · by_contra hwY
          exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, p, hpA, hpc, hyp, w, hw, hwy, hwY⟩)
      exact mem_biUnion.mpr ⟨p.1, mem_filter.mpr ⟨(hA.1 p hpA).1, hpY⟩, hyp⟩
    calc RemIn.card ≤ (PY.biUnion id).card := card_le_card hsub
      _ ≤ ∑ e ∈ PY, e.card := card_biUnion_le
      _ = ∑ _e ∈ PY, 2 := sum_congr rfl fun e he => pair2 (mem_filter.mp he).1
      _ = 2 * PY.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsp1 := card_sdiff_add_card_inter S₂ (cover c col)
  have hsp2 := card_sdiff_add_card_eq_card (filter_subset (fun y => ∃ p ∈ A, p.2 = col ∧ y ∈ p.1 ∧ ∃ v ∈ p.1, v ≠ y ∧ v ∉ Y) Rem)
  have hle_cov : (S₂ ∩ cover c col).card ≤ (Y ∩ cover c col).card :=
    card_le_card (inter_subset_inter hS₂Y Subset.rfl)
  change RemIn.card + RemExt.card = Rem.card at hsp2
  change Rem.card + (S₂ ∩ cover c col).card = S₂.card at hsp1
  change S₂.card ≤ (Y ∩ cover c col).card + 2 * PY.card + Bok.card
  omega

private lemma sum_pd_subset_identity (M : S) (Ssub : B) :
    2 * (∑ v ∈ Ssub, pd M v) + 2 * ((Pairs M).filter fun e => Disjoint e Ssub).card =
      (∑ v : V, pd M v) + 2 * ((Pairs M).filter fun e => e ⊆ Ssub).card := by
  have hS : ∑ v ∈ Ssub, pd M v = ∑ e ∈ Pairs M, (e ∩ Ssub).card := by
    simpa [pd, PairDegree] using (sum_inter_incidence (Pairs M) id Ssub).symm
  have hU : ∑ v : V, pd M v = ∑ e ∈ Pairs M, 2 := by
    have h := sum_inter_incidence (Pairs M) id (univ : B)
    simp only [id, inter_univ] at h
    rw [show ∑ v : V, pd M v = ∑ v ∈ (univ : B), ((Pairs M).filter fun e => v ∈ e).card from rfl, ← h]
    exact sum_congr rfl fun e he => pair2 he
  have hpt (e : B) (he : e ∈ Pairs M) :
      2 * (e ∩ Ssub).card + (if Disjoint e Ssub then 2 else 0) =
        2 + (if e ⊆ Ssub then 2 else 0) := by
    have he2 : e.card = 2 := pair2 he
    have hle : (e ∩ Ssub).card ≤ 2 := (card_le_card inter_subset_left).trans he2.le
    by_cases h0 : (e ∩ Ssub).card = 0
    · have hdisj : Disjoint e Ssub := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
      have hnsub : ¬ e ⊆ Ssub := fun hs => by rw [inter_eq_left.mpr hs, he2] at h0; omega
      simp [h0, hdisj, hnsub]
    · by_cases h2 : (e ∩ Ssub).card = 2
      · have hsub : e ⊆ Ssub := by
          have heq := eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := Ssub)) (by omega)
          intro v hv; exact (mem_inter.mp (heq ▸ hv)).2
        have hndisj : ¬ Disjoint e Ssub := fun hd => by
          rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at h2; omega
        simp [h2, hsub, hndisj]
      · have h1 : (e ∩ Ssub).card = 1 := by omega
        have hndisj : ¬ Disjoint e Ssub := fun hd => by
          rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at h1; omega
        have hnsub : ¬ e ⊆ Ssub := fun hs => by rw [inter_eq_left.mpr hs, he2] at h1; omega
        simp [h1, hndisj, hnsub]
  have hs := sum_congr rfl hpt
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← hS, ← hU] at hs
  have hd : ∑ e ∈ Pairs M, (if Disjoint e Ssub then 2 else 0) =
      2 * ((Pairs M).filter fun e => Disjoint e Ssub).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have hi : ∑ e ∈ Pairs M, (if e ⊆ Ssub then 2 else 0) =
      2 * ((Pairs M).filter fun e => e ⊆ Ssub).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rw [hd, hi] at hs
  exact hs

private lemma sum_pd_subset_le (M : S) (Ssub : B) {k : ℕ}
    (hk : ((Pairs M).filter fun e => e ⊆ Ssub).card ≤ k) :
    2 * (∑ v ∈ Ssub, pd M v) + 2 * ((Pairs M).filter fun e => Disjoint e Ssub).card ≤
      (∑ v : V, pd M v) + 2 * k := by
  have hid := sum_pd_subset_identity M Ssub
  have hcard : ((Pairs M).filter fun e => e ⊆ Ssub).card ≤ k := by
    convert hk using 2
  omega

private lemma block_of_P_ne {L M : S} (hM : QuadCore L M)
    {x0 : V} (_hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7)
    {F : Finset I} (hFsub : F ⊆ (univ : Finset I) \ used c A x)
    {p : Entry} (hp : p ∈ A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ nb (remaining M A) x).Nonempty) :
    ∃ y ∈ nb (remaining M A) x, ∃ z ∈ (univ : B) \ insert x (nb (remaining M A) x),
      p.1 = {y, z} ∧ 6 ≤ rdeg M A z := by
  have hdx := huniq x hxx0
  have h9x := rdeg_add_used_le_of_pd hM hc hA hdx (by omega)
  obtain ⟨hpA, hiF, y, hyp⟩ := mem_filter.mp hp
  obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
  have hix : p.2 ∉ used c A x := (mem_sdiff.mp (hFsub hiF)).2
  obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
  have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
  obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hix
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
  exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩, he, by omega⟩

private lemma used_eq_two_of_rdeg7_ne {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) :
    (used c A x).card = 2 := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hdx := huniq x hxx0
  have h9x := rdeg_add_used_le_of_pd hM hc hA hdx (by omega)
  by_contra hne2
  have hux1 : (used c A x).card ≤ 1 := by omega
  have hFge5 : 5 ≤ ((univ : Finset I) \ used c A x).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨F, hFsub, hF5⟩ := exists_subset_card_eq hFge5
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  let R := (Triples M).attach.filter fun b => c b ∈ F
  have hR12 : R.card ≤ 12 := by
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
    have hj0 := hpos j₀
    omega
  obtain ⟨hmass, _, _⟩ := sum_cover_inter_le_mass hL hM hc F Y
  change 2 * ∑ i ∈ F, (Y ∩ cover c i).card ≤ Y.card.choose 2 + 3 * R.card at hmass
  rw [hY7, show Nat.choose 7 2 = 21 by decide] at hmass
  have htotY : (∑ i ∈ F, (Y \ cover c i).card) + (∑ i ∈ F, (Y ∩ cover c i).card) = 35 := by
    rw [← sum_add_distrib]
    calc ∑ i ∈ F, ((Y \ cover c i).card + (Y ∩ cover c i).card)
        = ∑ _i ∈ F, 7 := sum_congr rfl fun i _ => by rw [card_sdiff_add_card_inter, hY7]
      _ = 35 := by rw [sum_const, smul_eq_mul, hF5]
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z := P.biUnion fun p => p.1 \ Y
  have hPge7 : 7 ≤ P.card := by
    have hle := P_ge_sum_sdiff_cover hA hmin hFsub (by
      intro p hp
      obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 hFsub hp
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
      refine ⟨y, ⟨hy, by simp [he]⟩, fun w ⟨hwY, hwp⟩ => ?_⟩
      rw [he] at hwp
      exact (show w = y ∨ w = z by simpa using hwp).resolve_right (fun e => hzY' (e ▸ hwY)))
    change ∑ i ∈ F, (Y \ cover c i).card ≤ P.card at hle
    omega
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 hFsub hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hxZ : x ∉ Z := fun h => (mem_sdiff.mp (hZW h)).2 (mem_insert_self _ _)
  have hz_info (z : V) (hz : z ∈ Z) :
      6 ≤ rdeg M A z ∧ (P.filter fun p => z ∈ p.1).card ≤ if z = x0 then 3 else 2 := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, _, he, hrw⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 hFsub hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    have hle : (P.filter fun p => z ∈ p.1).card ≤ ac A z := card_le_card hsub
    have hspz := residual_split hA z
    refine ⟨hrw, ?_⟩
    split_ifs with hzx0
    · subst hzx0; omega
    · have := huniq z hzx0; omega
  have hP_le_Z : P.card ≤ 2 * Z.card + 1 := by
    have hun : P ⊆ Z.biUnion fun z => P.filter fun p => z ∈ p.1 := by
      intro p hp
      obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 hFsub hp
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
      exact mem_biUnion.mpr ⟨z, hzZ, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have h1 := (card_le_card hun).trans card_biUnion_le
    have h2 : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card ≤ ∑ z ∈ Z, (if z = x0 then 3 else 2) :=
      sum_le_sum fun z hz => (hz_info z hz).2
    have h3 : ∑ z ∈ Z, (if z = x0 then 3 else 2) ≤ 2 * Z.card + 1 := by
      have heq : ∑ z ∈ Z, (if z = x0 then 3 else 2) =
          ∑ _z ∈ Z, 2 + ∑ z ∈ Z, (if z = x0 then 1 else 0) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun z _ => by split_ifs <;> omega
      rw [heq, sum_const, smul_eq_mul, mul_comm, sum_ite_eq']
      split_ifs <;> omega
    omega
  have hZge3 : 3 ≤ Z.card := by omega
  have hZle4 : Z.card ≤ 4 := by rw [← hW4]; exact card_le_card hZW
  have hsum_degY_le : ∑ z ∈ Z, (nb E z ∩ Y).card ≤ P.card := by
    rw [double_count_nb E Z Y]
    have hay_sum : P.card = ∑ y ∈ Y, (P.filter fun p => y ∈ p.1).card := by
      have hun : P = Y.biUnion fun y => P.filter fun p => y ∈ p.1 := by
        ext p; simp only [mem_biUnion, mem_filter]
        exact ⟨fun hp => by obtain ⟨y, hy, _, _, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 hFsub hp; exact ⟨y, hy, hp, by simp [he]⟩,
          fun ⟨_, _, hp, _⟩ => hp⟩
      conv_lhs => rw [hun]
      rw [card_biUnion (fun a ha b hb hab => by
        change Disjoint _ _; rw [disjoint_left]; intro p hpa hpb
        obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 hFsub (mem_filter.mp hpa).1
        have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
        have hae : a ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpa).2
        have hbe : b ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpb).2
        have hay : a = y := (show a = y ∨ a = z by simpa using hae).resolve_right (fun e => hzY' (e ▸ ha))
        have hby : b = y := (show b = y ∨ b = z by simpa using hbe).resolve_right (fun e => hzY' (e ▸ hb))
        exact hab (hay.trans hby.symm))]
    rw [hay_sum]
    refine sum_le_sum fun y hy => ?_
    have hFsuby : F ⊆ used c A y := fun i hiF => by
      have hun := no_add hA hmin (mem_nb.mp hy)
      exact (mem_union.mp (hun ▸ mem_univ i)).resolve_left (mem_sdiff.mp (hFsub hiF)).2
    have hay_eq : (pc A y ∩ F).card = (P.filter fun p => y ∈ p.1).card := by
      refine (card_bij (fun p _ => p.2) ?_ ?_ ?_).symm
      · intro p hp; obtain ⟨hpP, hyp⟩ := mem_filter.mp hp; obtain ⟨hpA, hiF, _⟩ := mem_filter.mp hpP
        exact mem_inter.mpr ⟨mem_pc.mpr ⟨p, hpA, hyp, rfl⟩, hiF⟩
      · intro p hp q hq heq; by_contra hne
        exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq)
          (mem_filter.mp hp).2 (mem_filter.mp hq).2
      · intro i hi; obtain ⟨hipc, hiF⟩ := mem_inter.mp hi; obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hipc
        exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpi.symm ▸ hiF, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, hpi⟩
    have htd_lb : 5 ≤ td M y + (P.filter fun p => y ∈ p.1).card := by
      have hsub : F ⊆ tc c y ∪ (pc A y ∩ F) := fun i hiF => by
        rcases mem_union.mp (hFsuby hiF) with ht | hp
        · exact mem_union_left _ ht
        · exact mem_union_right _ (mem_inter.mpr ⟨hp, hiF⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [hF5, tc_card hc, hay_eq] at hle; exact hle
    have hdegZ_le : (nb E y ∩ Z).card + 1 ≤ rdeg M A y := by
      have hsub : insert x (nb E y ∩ Z) ⊆ nb E y := fun w hw => by
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hy)
        · exact (mem_inter.mp hw).1
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (fun h => hxZ (mem_inter.mp h).2), nb_card hrem2] at hle; exact hle
    have hay_le_ac : (P.filter fun p => y ∈ p.1).card ≤ ac A y := by
      rw [← hay_eq]
      have hpc : (pc A y).card = ac A y := by
        have h1 := used_card hc hA y; have h2 := tc_card hc y
        have hd : Disjoint (tc c y) (pc A y) := disjoint_left.mpr fun i hi hj => by
          obtain ⟨T, hyT, hTi⟩ := mem_tc.mp hi; obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hj
          exact disjoint_left.mp ((hA.1 p hpA).2 T (hTi.trans hpi.symm)) hyT hyp
        rw [used, card_union_of_disjoint hd, h2] at h1; omega
      exact (card_le_card inter_subset_left).trans hpc.le
    have hsp := residual_split hA y
    have hbd := d_bound hM y
    omega
  have hdeg_split (z : V) (hz : z ∈ Z) :
      6 ≤ (nb E z ∩ Y).card + (nb E z ∩ Z).card + (W \ Z).card := by
    have hsub : nb E z ⊆ (nb E z ∩ Y) ∪ (nb E z ∩ Z) ∪ (W \ Z) := fun w hw => by
      by_cases hwY : w ∈ Y
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hw, hwY⟩))
      · have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hw; rw [pair_comm] at h
          exact (mem_sdiff.mp (hZW hz)).2 (mem_insert_of_mem (mem_nb.mpr h))
        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        by_cases hwZ : w ∈ Z
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hw, hwZ⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwW, hwZ⟩)
    have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [nb_card hrem2] at hle
    have hrz := (hz_info z hz).1
    change rdeg M A z ≤ _ at hle; omega
  have hedge_degZ {a b : V} (ha : a ∈ Z) (hb : b ∈ Z) (hab : ({a, b} : B) ∈ E) :
      (nb E a ∩ Z).card + (nb E b ∩ Z).card ≤ Z.card := by
    have hdisj : Disjoint (nb E a ∩ Z) (nb E b ∩ Z) := by
      rw [disjoint_left]; intro d hda hdb
      exact s6_triangle_free hM hx0_pd huniq hc hA hmin
        (hz_info a ha).1 (hz_info b hb).1 (hz_info d (mem_inter.mp hda).2).1
        hab (mem_nb.mp (mem_inter.mp hda).1) (mem_nb.mp (mem_inter.mp hdb).1)
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have htwoE_le : ∑ z ∈ Z, (nb E z ∩ Z).card ≤ if Z.card = 4 then 8 else 4 := by
    by_cases he : ∃ a ∈ Z, ∃ b ∈ nb E a ∩ Z, True
    · obtain ⟨a, haZ, b, hb, _⟩ := he
      obtain ⟨habE, hbZ⟩ := mem_inter.mp hb
      have hab_ne : a ≠ b := mem_pair_ne (mem_sdiff.mp (mem_nb.mp habE)).1
      have hab := hedge_degZ haZ hbZ (mem_nb.mp habE)
      rcases (show Z.card = 4 ∨ Z.card = 3 by omega) with hZ4 | hZ3
      · rw [if_pos hZ4]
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
          · intro hv; by_cases h1 : v = a ∨ v = b
            · rcases h1 with rfl | rfl <;> simp
            · have hv' : v ∈ Z \ {a, b} := mem_sdiff.mpr ⟨hv, by simpa using h1⟩
              rw [hremEq] at hv'; rcases (show v = d ∨ v = e by simpa using hv') with rfl | rfl <;> simp
          · intro hv; rcases (show v = a ∨ v = b ∨ v = d ∨ v = e by simpa using hv) with rfl | rfl | rfl | rfl <;> assumption
        have hsum4 : ∑ z ∈ Z, (nb E z ∩ Z).card =
            (nb E a ∩ Z).card + (nb E b ∩ Z).card + (nb E d ∩ Z).card + (nb E e ∩ Z).card := by
          rw [hZeq, sum_insert (by simp [hab_ne, hda.symm, hea.symm]),
            sum_insert (by simp [hdb.symm, heb.symm]), sum_insert (by simp [hde]), sum_singleton]; omega
        have hde4 : (nb E d ∩ Z).card + (nb E e ∩ Z).card ≤ 4 := by
          by_cases hdeE : ({d, e} : B) ∈ E
          · have := hedge_degZ hdZ heZ hdeE; omega
          · have hd2 : (nb E d ∩ Z).card ≤ 2 := by
              have hsub : nb E d ∩ Z ⊆ {a, b} := fun w hw => by
                obtain ⟨hwE, hwZ⟩ := mem_inter.mp hw; rw [hZeq] at hwZ
                rcases (show w = a ∨ w = b ∨ w = d ∨ w = e by simpa using hwZ) with rfl | rfl | hd_eq | he_eq
                · simp
                · simp
                · exact (not_self_nb d (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hd_eq ▸ hwE))).1)).elim
                · exact (hdeE (mem_nb.mp (he_eq ▸ hwE))).elim
              exact (card_le_card hsub).trans (card_pair hab_ne).le
            have he2 : (nb E e ∩ Z).card ≤ 2 := by
              have hsub : nb E e ∩ Z ⊆ {a, b} := fun w hw => by
                obtain ⟨hwE, hwZ⟩ := mem_inter.mp hw; rw [hZeq] at hwZ
                rcases (show w = a ∨ w = b ∨ w = d ∨ w = e by simpa using hwZ) with rfl | rfl | hd_eq | he_eq
                · simp
                · simp
                · exact (hdeE (by rw [pair_comm]; exact mem_nb.mp (hd_eq ▸ hwE))).elim
                · exact (not_self_nb e (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (he_eq ▸ hwE))).1)).elim
              exact (card_le_card hsub).trans (card_pair hab_ne).le
            omega
        omega
      · rw [if_neg (by omega)]
        have hrem1Z : (Z \ {a, b}).card = 1 := by
          rw [card_sdiff_of_subset (by intro v hv; rcases (show v = a ∨ v = b by simpa using hv) with rfl | rfl <;> assumption),
            hZ3, card_pair hab_ne]
        obtain ⟨d, hremEq⟩ := card_eq_one.mp hrem1Z
        have hdZ : d ∈ Z := (mem_sdiff.mp (hremEq ▸ mem_singleton_self d)).1
        have hda : d ≠ a := fun h => (mem_sdiff.mp (hremEq ▸ mem_singleton_self d)).2 (by simp [h])
        have hdb : d ≠ b := fun h => (mem_sdiff.mp (hremEq ▸ mem_singleton_self d)).2 (by simp [h])
        have hZeq : Z = {a, b, d} := by
          ext v; constructor
          · intro hv; by_cases h1 : v = a ∨ v = b
            · rcases h1 with rfl | rfl <;> simp
            · have hv' : v ∈ Z \ {a, b} := mem_sdiff.mpr ⟨hv, by simpa using h1⟩
              rw [hremEq] at hv'; simp [mem_singleton.mp hv']
          · intro hv; rcases (show v = a ∨ v = b ∨ v = d by simpa using hv) with rfl | rfl | rfl <;> assumption
        have hsum3 : ∑ z ∈ Z, (nb E z ∩ Z).card =
            (nb E a ∩ Z).card + (nb E b ∩ Z).card + (nb E d ∩ Z).card := by
          rw [hZeq, sum_insert (by simp [hab_ne, hda.symm]), sum_insert (by simp [hdb.symm]), sum_singleton]; omega
        have hd1 : (nb E d ∩ Z).card ≤ 1 := by
          by_contra! hgt1
          have hsub : nb E d ∩ Z ⊆ {a, b} := fun w hw => by
            obtain ⟨hwE, hwZ⟩ := mem_inter.mp hw; rw [hZeq] at hwZ
            rcases (show w = a ∨ w = b ∨ w = d by simpa using hwZ) with rfl | rfl | hd_eq
            · simp
            · simp
            · exact (not_self_nb d (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hd_eq ▸ hwE))).1)).elim
          have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hab_ne]; omega)
          have had : ({d, a} : B) ∈ E := mem_nb.mp (mem_inter.mp (heq ▸ mem_insert_self a {b})).1
          have hbd : ({d, b} : B) ∈ E := mem_nb.mp (mem_inter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self b))).1
          exact s6_triangle_free hM hx0_pd huniq hc hA hmin
            (hz_info a haZ).1 (hz_info b hbZ).1 (hz_info d hdZ).1
            (mem_nb.mp habE) (by rwa [pair_comm]) (by rwa [pair_comm])
        omega
    · push Not at he
      have h0 : ∑ z ∈ Z, (nb E z ∩ Z).card = 0 := sum_eq_zero fun z hz =>
        card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => he z hz w hw)
      split_ifs <;> omega
  have hsum_deg := sum_le_sum hdeg_split
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    card_sdiff_of_subset hZW, hW4] at hsum_deg
  rcases (show Z.card = 4 ∨ Z.card = 3 by omega) with hZ4 | hZ3
  · rw [hZ4] at hsum_deg hP_le_Z; rw [if_pos hZ4] at htwoE_le; omega
  · rw [hZ3] at hsum_deg hP_le_Z; rw [if_neg (by omega)] at htwoE_le; omega

private lemma x0_not_mem_Y_of_rdeg7_ne {L M : S} (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) (hux2 : (used c A x).card = 2)
    (hZle3 : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x).card ≤ 3)
    (hPle6 : (A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).card ≤ 6) :
    x0 ∉ nb (remaining M A) x := by
  intro hx0Y
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let U := used c A x
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z := P.biUnion fun p => p.1 \ Y
  have hF4 : F.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux2]
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hx0W : x0 ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hx0Y)
  have hx0Z : x0 ∉ Z := fun h => hx0W (hZW h)
  have hxZ : x ∉ Z := fun h => (mem_sdiff.mp (hZW h)).2 (mem_insert_self _ _)
  let ay (y : V) := (P.filter fun p => y ∈ p.1).card
  let by_ (y : V) := (used c A y ∩ U).card
  have hFsuby (y : V) (hy : y ∈ Y) : F ⊆ used c A y := fun i hiF => by
    have hun := no_add hA hmin (mem_nb.mp hy)
    exact (mem_union.mp (hun ▸ mem_univ i)).resolve_left (mem_sdiff.mp hiF).2
  have hay_eq (y : V) (hy : y ∈ Y) : (pc A y ∩ F).card = ay y := by
    refine (card_bij (fun p _ => p.2) ?_ ?_ ?_).symm
    · intro p hp; obtain ⟨hpP, hyp⟩ := mem_filter.mp hp; obtain ⟨hpA, hiF, _⟩ := mem_filter.mp hpP
      exact mem_inter.mpr ⟨mem_pc.mpr ⟨p, hpA, hyp, rfl⟩, hiF⟩
    · intro p hp q hq heq; by_contra hne
      exact disjoint_left.mp ((hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2 heq)
        (mem_filter.mp hp).2 (mem_filter.mp hq).2
    · intro i hi; obtain ⟨hipc, hiF⟩ := mem_inter.mp hi; obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hipc
      exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpi.symm ▸ hiF, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, hpi⟩
  have htd_lb (y : V) (hy : y ∈ Y) : 4 ≤ td M y + ay y := by
    have hsub : F ⊆ tc c y ∪ (pc A y ∩ F) := fun i hiF => by
      rcases mem_union.mp (hFsuby y hy hiF) with ht | hp
      · exact mem_union_left _ ht
      · exact mem_union_right _ (mem_inter.mpr ⟨hp, hiF⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [hF4, tc_card hc, hay_eq y hy] at hle; exact hle
  have hay_le_Z (y : V) (hy : y ∈ Y) : (nb E y ∩ Z).card + ay y ≤ Z.card := by
    let PyZ : B := Z.filter fun z => ∃ p ∈ P, p.1 = {y, z}
    have hdisj : Disjoint (nb E y ∩ Z) PyZ := by
      rw [disjoint_left]; intro z hzE hzP
      obtain ⟨p, hpP, hp1⟩ := (mem_filter.mp hzP).2
      exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hzE).1)).2 (mem_image.mpr ⟨p, (mem_filter.mp hpP).1, hp1⟩)
    have hay_le : ay y ≤ PyZ.card := by
      have hpick : ∀ p ∈ P.filter (fun p => y ∈ p.1), ∃ z ∈ PyZ, p.1 = {y, z} := by
        intro p hp; obtain ⟨hpP, hyp⟩ := mem_filter.mp hp
        obtain ⟨y', hy', z, hzW, hp1, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hpP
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
        exact (hA.2 p1 (mem_filter.mp (mem_filter.mp h1').1).1 p2 (mem_filter.mp (mem_filter.mp h2').1).1 hne).1
          ((hg p1 h1').2.trans (heq ▸ (hg p2 h2').2.symm))
    have hle := card_le_card (union_subset (inter_subset_right (s₁ := nb E y)) (filter_subset (fun z => ∃ p ∈ P, p.1 = {y, z}) Z))
    rw [card_union_of_disjoint hdisj] at hle; omega
  have htdx0 : td M x0 ≤ 1 := by have := d_bound hM x0; omega
  have hayx0_ge3 : 3 ≤ ay x0 := by have := htd_lb x0 hx0Y; omega
  have hZ3 : Z.card = 3 := by have := hay_le_Z x0 hx0Y; change Z.card ≤ 3 at hZle3; omega
  have hdegZx0_0 : (nb E x0 ∩ Z).card = 0 := by have := hay_le_Z x0 hx0Y; omega
  have hy_bound (y : V) (hy : y ∈ Y) :
      (nb E y ∩ Z).card + by_ y + (if y = x0 then 3 else 0) ≤ 2 + ay y := by
    split_ifs with hy0
    · rw [hy0]
      have hby2 : by_ x0 ≤ 2 := (card_le_card inter_subset_right).trans hux2.le
      omega
    · have huy_eq : (used c A y).card = 4 + by_ y := by
        have hsp := card_sdiff_add_card_inter (used c A y) U
        have h1 : used c A y \ U = F := by
          ext i; simp only [mem_sdiff, U, F, mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨hFsuby y hy (mem_sdiff.mpr ⟨mem_univ i, h⟩), h⟩⟩
        rw [h1, hF4] at hsp; exact hsp.symm
      have hdegZ_le : (nb E y ∩ Z).card + 1 ≤ rdeg M A y := by
        have hsub : insert x (nb E y ∩ Z) ⊆ nb E y := fun w hw => by
          rcases mem_insert.mp hw with rfl | hw
          · exact mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hy)
          · exact (mem_inter.mp hw).1
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (fun h => hxZ (mem_inter.mp h).2), nb_card hrem2] at hle; exact hle
      have hsp := residual_split hA y; have hbd := d_bound hM y
      have huc := used_card hc hA y; have htl := htd_lb y hy
      omega
  have hay_sum : P.card = ∑ y ∈ Y, ay y := by
    have hun : P = Y.biUnion fun y => P.filter fun p => y ∈ p.1 := by
      ext p; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hp => by obtain ⟨y, hy, _, _, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp; exact ⟨y, hy, hp, by simp [he]⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    rw [hun, card_biUnion (fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro p hpa hpb
      obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hpa).1
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
      have hae : a ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpa).2
      have hbe : b ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpb).2
      have hay : a = y := (show a = y ∨ a = z by simpa using hae).resolve_right (fun e => hzY' (e ▸ ha))
      have hby : b = y := (show b = y ∨ b = z by simpa using hbe).resolve_right (fun e => hzY' (e ▸ hb))
      exact hab (hay.trans hby.symm))]
  have hsum_main : (∑ z ∈ Z, (nb E z ∩ Y).card) + (∑ y ∈ Y, by_ y) + 3 ≤ 14 + P.card := by
    rw [double_count_nb E Z Y, hay_sum]
    have hs := sum_le_sum hy_bound
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos hx0Y, sum_add_distrib,
      sum_const, smul_eq_mul, hY7] at hs
    exact hs
  have hz_r6 (z : V) (hz : z ∈ Z) : 6 ≤ rdeg M A z := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, _, he, hrw⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hrw
  have hpz_le_F (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ (used c A z ∩ F).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp; have h1 := (mem_filter.mp (mem_coe.mp hp)).1; have h2 := (mem_filter.mp (mem_coe.mp hp)).2
      exact mem_coe.mpr (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp h1).1, h2, rfl⟩), (mem_filter.mp h1).2.1⟩)
    · intro p1 h1 p2 h2 heq; by_contra hne
      have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
      exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp h1').1).1 p2 (mem_filter.mp (mem_filter.mp h2').1).1 hne).2 heq)
        (mem_filter.mp h1').2 (mem_filter.mp h2').2
  have huz3_all (z : V) (hz : z ∈ Z) : (used c A z).card ≤ 3 := by
    have hzx0 : z ≠ x0 := fun e => hx0Z (e ▸ hz)
    have hrz := hz_r6 z hz; have hsp := residual_split hA z
    have := rdeg_add_used_le_of_pd hM hc hA (huniq z hzx0) (by omega); omega
  have hpz_le2 (z : V) (hz : z ∈ Z) : (P.filter fun p => z ∈ p.1).card ≤ 2 := by
    have hzx0 : z ≠ x0 := fun e => hx0Z (e ▸ hz)
    have hrz := hz_r6 z hz; have hsp := residual_split hA z; have hpd := huniq z hzx0
    have hsub : P.filter (fun p => z ∈ p.1) ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    have hle := card_le_card hsub; change _ ≤ ac A z at hle; omega
  have hdeg_splitZ (z : V) (hz : z ∈ Z) : 5 ≤ (nb E z ∩ Y).card + (nb E z ∩ Z).card := by
    have hsub : nb E z ⊆ (nb E z ∩ Y) ∪ (nb E z ∩ Z) ∪ (W \ Z) := fun w hw => by
      by_cases hwY : w ∈ Y
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hw, hwY⟩))
      · have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hw; rw [pair_comm] at h
          exact (mem_sdiff.mp (hZW hz)).2 (mem_insert_of_mem (mem_nb.mpr h))
        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        by_cases hwZ : w ∈ Z
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hw, hwZ⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwW, hwZ⟩)
    have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [nb_card hrem2, card_sdiff_of_subset hZW, hW4, hZ3] at hle
    have hrz := hz_r6 z hz; change rdeg M A z ≤ _ at hle; omega
  have hby_sum_split {c0 c1 : I} (hc01 : c0 ≠ c1) (hUeq : U = {c0, c1}) :
      ∑ y ∈ Y, by_ y = (Y.filter fun y => c0 ∈ used c A y).card + (Y.filter fun y => c1 ∈ used c A y).card := by
    have hpt (y : V) : by_ y = (if c0 ∈ used c A y then 1 else 0) + (if c1 ∈ used c A y then 1 else 0) := by
      change (used c A y ∩ U).card = _
      rw [hUeq]
      by_cases h0 : c0 ∈ used c A y <;> by_cases h1 : c1 ∈ used c A y
      · have heq : used c A y ∩ ({c0, c1} : Finset I) = {c0, c1} := by ext i; simp [h0, h1]
        rw [heq, card_pair hc01, if_pos h0, if_pos h1]
      · have heq : used c A y ∩ ({c0, c1} : Finset I) = {c0} := by
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hi, h⟩ => h.resolve_right (fun e => h1 (e ▸ hi)), fun e => ⟨e ▸ h0, Or.inl e⟩⟩
        rw [heq, card_singleton, if_pos h0, if_neg h1]
      · have heq : used c A y ∩ ({c0, c1} : Finset I) = {c1} := by
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hi, h⟩ => h.resolve_left (fun e => h0 (e ▸ hi)), fun e => ⟨e ▸ h1, Or.inr e⟩⟩
        rw [heq, card_singleton, if_neg h0, if_pos h1]
      · have heq : used c A y ∩ ({c0, c1} : Finset I) = ∅ := by
          ext i; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          intro hi h; rcases h with rfl | rfl <;> contradiction
        rw [heq, card_empty, if_neg h0, if_neg h1]
    calc ∑ y ∈ Y, by_ y = ∑ y ∈ Y, ((if c0 ∈ used c A y then 1 else 0) + (if c1 ∈ used c A y then 1 else 0)) :=
          sum_congr rfl fun y _ => hpt y
      _ = (Y.filter fun y => c0 ∈ used c A y).card + (Y.filter fun y => c1 ∈ used c A y).card := by
          rw [sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
  have hYu_ge {u : I} {z : V} (huz : u ∉ used c A z) :
      (nb E z ∩ Y).card ≤ (Y.filter fun y => u ∈ used c A y).card := by
    refine card_le_card fun y hy => ?_
    obtain ⟨hyz, hyY⟩ := mem_inter.mp hy
    have hun := no_add hA hmin (mem_nb.mp hyz)
    exact mem_filter.mpr ⟨hyY, (mem_union.mp (hun ▸ mem_univ u)).resolve_left huz⟩
  by_cases hZedge : ∃ a ∈ Z, ∃ b ∈ nb E a ∩ Z, True
  · obtain ⟨a, haZ, b, hb, _⟩ := hZedge
    obtain ⟨habE, hbZ⟩ := mem_inter.mp hb
    have hab_ne : a ≠ b := mem_pair_ne (mem_sdiff.mp (mem_nb.mp habE)).1
    have hrem1Z : (Z \ {a, b}).card = 1 := by
      rw [card_sdiff_of_subset (by intro v hv; rcases (show v = a ∨ v = b by simpa using hv) with rfl | rfl <;> assumption),
        hZ3, card_pair hab_ne]
    obtain ⟨d, hremEq⟩ := card_eq_one.mp hrem1Z
    have hdZ : d ∈ Z := (mem_sdiff.mp (hremEq ▸ mem_singleton_self d)).1
    have hda : d ≠ a := fun h => (mem_sdiff.mp (hremEq ▸ mem_singleton_self d)).2 (by simp [h])
    have hdb : d ≠ b := fun h => (mem_sdiff.mp (hremEq ▸ mem_singleton_self d)).2 (by simp [h])
    have hZeq : Z = {a, b, d} := by
      ext v; constructor
      · intro hv; by_cases h1 : v = a ∨ v = b
        · rcases h1 with rfl | rfl <;> simp
        · have hv' : v ∈ Z \ {a, b} := mem_sdiff.mpr ⟨hv, by simpa using h1⟩
          rw [hremEq] at hv'; simp [mem_singleton.mp hv']
      · intro hv; rcases (show v = a ∨ v = b ∨ v = d by simpa using hv) with rfl | rfl | rfl <;> assumption
    have hd_tri : ¬ (({a, d} : B) ∈ E ∧ ({b, d} : B) ∈ E) := fun ⟨had, hbd⟩ =>
      s6_triangle_free hM hx0_pd huniq hc hA hmin (hz_r6 a haZ) (hz_r6 b hbZ) (hz_r6 d hdZ)
        (mem_nb.mp habE) had hbd
    have hdegZ_ab : (nb E a ∩ Z).card + (nb E b ∩ Z).card ≤ 3 := by
      have hdisj : Disjoint (nb E a ∩ Z) (nb E b ∩ Z) := disjoint_left.mpr fun w hwa hwb =>
        s6_triangle_free hM hx0_pd huniq hc hA hmin (hz_r6 a haZ) (hz_r6 b hbZ) (hz_r6 w (mem_inter.mp hwa).2)
          (mem_nb.mp habE) (mem_nb.mp (mem_inter.mp hwa).1) (mem_nb.mp (mem_inter.mp hwb).1)
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hZ3.le
    have hdegZ_d : (nb E d ∩ Z).card ≤ 1 := by
      by_contra! hgt1
      have hsub : nb E d ∩ Z ⊆ {a, b} := fun w hw => by
        obtain ⟨hwE, hwZ⟩ := mem_inter.mp hw; rw [hZeq] at hwZ
        rcases (show w = a ∨ w = b ∨ w = d by simpa using hwZ) with rfl | rfl | hd_eq
        · simp
        · simp
        · exact (not_self_nb d (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hd_eq ▸ hwE))).1)).elim
      have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hab_ne]; omega)
      have had : ({d, a} : B) ∈ E := mem_nb.mp (mem_inter.mp (heq ▸ mem_insert_self a {b})).1
      have hbd : ({d, b} : B) ∈ E := mem_nb.mp (mem_inter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self b))).1
      exact hd_tri ⟨by rwa [pair_comm], by rwa [pair_comm]⟩
    have hdegY_a := hdeg_splitZ a haZ
    have hdegY_b := hdeg_splitZ b hbZ
    have hdegY_d := hdeg_splitZ d hdZ
    have hdegZa_ge1 : 1 ≤ (nb E a ∩ Z).card := card_pos.mpr ⟨b, hb⟩
    have hdegZb_ge1 : 1 ≤ (nb E b ∩ Z).card :=
      card_pos.mpr ⟨a, mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp habE), haZ⟩⟩
    have hsumZ_eq : ∑ z ∈ Z, (nb E z ∩ Y).card =
        (nb E a ∩ Y).card + (nb E b ∩ Y).card + (nb E d ∩ Y).card := by
      rw [hZeq, sum_insert (by simp [hab_ne, hda.symm]), sum_insert (by simp [hdb.symm]), sum_singleton]; omega
    have hdisj_ab : Disjoint (used c A a) (used c A b) := by
      have hun := no_add hA hmin (mem_nb.mp habE)
      have hci := card_union_add_card_inter (used c A a) (used c A b)
      rw [hun, card_univ, Fintype.card_fin] at hci
      have h3a := huz3_all a haZ; have h3b := huz3_all b hbZ
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨c0, c1, hc01, hUeq⟩ := card_eq_two.mp hux2
    have hby_eq := hby_sum_split hc01 hUeq
    have hboth_miss (u v : V) (huv_eq : (u = a ∧ v = b) ∨ (u = b ∧ v = a))
        (huZ : u ∈ Z) (hvZ : v ∈ Z) (huvE : ({u, v} : B) ∈ E)
        (h0 : c0 ∉ used c A u) (h1 : c1 ∉ used c A u) : False := by
      have hY0 := hYu_ge h0; have hY1 := hYu_ge h1
      have hUsub_v : U ⊆ used c A v := fun i hi => by
        have hun := no_add hA hmin huvE
        have hm := mem_union.mp (hun ▸ mem_univ i)
        change i ∈ used c A x at hi; rw [hUeq] at hi
        rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
        · exact hm.resolve_left h0
        · exact hm.resolve_left h1
      have hv_pz1 : (P.filter fun p => v ∈ p.1).card ≤ 1 := by
        have hF1 : (used c A v ∩ F).card ≤ 1 := by
          have hsp := card_sdiff_add_card_inter (used c A v) U
          have h1' : used c A v \ U = used c A v ∩ F := by ext i; simp [U, F]
          rw [h1', inter_eq_right.mpr hUsub_v, hux2] at hsp
          have := huz3_all v hvZ; omega
        have := hpz_le_F v hvZ; omega
      by_cases hud : ({u, d} : B) ∈ E
      · have hUsub_d : U ⊆ used c A d := fun i hi => by
          have hun := no_add hA hmin hud
          have hm := mem_union.mp (hun ▸ mem_univ i)
          change i ∈ used c A x at hi; rw [hUeq] at hi
          rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl
          · exact hm.resolve_left h0
          · exact hm.resolve_left h1
        have hd_pz1 : (P.filter fun p => d ∈ p.1).card ≤ 1 := by
          have hF1 : (used c A d ∩ F).card ≤ 1 := by
            have hsp := card_sdiff_add_card_inter (used c A d) U
            have h1' : used c A d \ U = used c A d ∩ F := by ext i; simp [U, F]
            rw [h1', inter_eq_right.mpr hUsub_d, hux2] at hsp
            have := huz3_all d hdZ; omega
          have := hpz_le_F d hdZ; omega
        have hP4 : P.card ≤ 4 := by
          have hun : P ⊆ Z.biUnion fun z => P.filter fun p => z ∈ p.1 := fun p hp => by
            obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
            have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
            exact mem_biUnion.mpr ⟨z, mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
          have hle := (card_le_card hun).trans card_biUnion_le
          have hu_ne_v : u ≠ v := mem_pair_ne (mem_sdiff.mp huvE).1
          have hu_ne_d : u ≠ d := mem_pair_ne (mem_sdiff.mp hud).1
          have hv_ne_d : v ≠ d := by rcases huv_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hdb.symm; exact hda.symm
          have hZeq' : Z = {u, v, d} := by
            have hsub : ({u, v, d} : B) ⊆ Z := by intro w hw; rcases (show w = u ∨ w = v ∨ w = d by simpa using hw) with rfl | rfl | rfl <;> assumption
            exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp [hu_ne_v, hu_ne_d]), card_pair hv_ne_d, hZ3])).symm
          rw [hZeq', sum_insert (by simp [hu_ne_v, hu_ne_d]), sum_insert (by simp [hv_ne_d]), sum_singleton] at hle
          have := hpz_le2 u huZ; omega
        have hduY : 3 ≤ (nb E u ∩ Y).card := by
          have hduZ : (nb E u ∩ Z).card ≤ 2 := by
            have hsub : nb E u ∩ Z ⊆ Z.erase u := fun w hw =>
              mem_erase.mpr ⟨fun e => not_self_nb u (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ (mem_inter.mp hw).1))).1), (mem_inter.mp hw).2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem huZ, hZ3])
          have := hdeg_splitZ u huZ; omega
        omega
      · have hduZ1 : (nb E u ∩ Z).card ≤ 1 := by
          have hsub : nb E u ∩ Z ⊆ {v} := fun w hw => by
            obtain ⟨hwE, hwZ⟩ := mem_inter.mp hw
            have hne_u : w ≠ u := fun e => not_self_nb u (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hwE))).1)
            have hne_d : w ≠ d := fun e => hud (e ▸ mem_nb.mp hwE)
            rw [hZeq] at hwZ
            rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases (show w = u ∨ w = v ∨ w = d by simpa using hwZ) with rfl | rfl | rfl <;> first | exact (hne_u rfl).elim | exact (hne_d rfl).elim | simp
            · rcases (show w = v ∨ w = u ∨ w = d by simpa using hwZ) with rfl | rfl | rfl <;> first | exact (hne_u rfl).elim | exact (hne_d rfl).elim | simp
          exact (card_le_card hsub).trans (card_singleton v).le
        have hduY4 : 4 ≤ (nb E u ∩ Y).card := by have := hdeg_splitZ u huZ; omega
        change P.card ≤ 6 at hPle6
        omega
    have ha_or_b0 : c0 ∉ used c A a ∨ c0 ∉ used c A b := by
      by_contra! h; exact disjoint_left.mp hdisj_ab h.1 h.2
    have ha_or_b1 : c1 ∉ used c A a ∨ c1 ∉ used c A b := by
      by_contra! h; exact disjoint_left.mp hdisj_ab h.1 h.2
    rcases ha_or_b0 with h0a | h0b <;> rcases ha_or_b1 with h1a | h1b
    · exact hboth_miss a b (Or.inl ⟨rfl, rfl⟩) haZ hbZ (mem_nb.mp habE) h0a h1a
    · have hY0 := hYu_ge h0a; have hY1 := hYu_ge h1b; change P.card ≤ 6 at hPle6; omega
    · have hY0 := hYu_ge h0b; have hY1 := hYu_ge h1a; change P.card ≤ 6 at hPle6; omega
    · exact hboth_miss b a (Or.inr ⟨rfl, rfl⟩) hbZ haZ (by rw [pair_comm]; exact mem_nb.mp habE) h0b h1b
  · push Not at hZedge
    have hdegY5 (z : V) (hz : z ∈ Z) : 5 ≤ (nb E z ∩ Y).card := by
      have h0 : (nb E z ∩ Z).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => hZedge z hz w hw)
      have := hdeg_splitZ z hz; omega
    have hsum15 : 15 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
      calc 15 = ∑ _z ∈ Z, 5 := by rw [sum_const, smul_eq_mul, hZ3]
        _ ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := sum_le_sum hdegY5
    have hPge4 : 4 ≤ P.card := by omega
    have hex_pz2 : ∃ z ∈ Z, 2 ≤ (P.filter fun p => z ∈ p.1).card := by
      by_contra! hle1
      have hun : P ⊆ Z.biUnion fun z => P.filter fun p => z ∈ p.1 := fun p hp => by
        obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
        have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
        exact mem_biUnion.mpr ⟨z, mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
      have hle := (card_le_card hun).trans card_biUnion_le
      have h3 : ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card ≤ 3 := by
        calc ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card
            ≤ ∑ _z ∈ Z, 1 := sum_le_sum fun z hz => by have := hle1 z hz; omega
          _ = 3 := by rw [sum_const, smul_eq_mul, hZ3, mul_one]
      omega
    obtain ⟨z, hzZ, hpz2⟩ := hex_pz2
    have huz3 := huz3_all z hzZ
    have hzF2 : 2 ≤ (used c A z ∩ F).card := by have := hpz_le_F z hzZ; omega
    have hzU1 : (used c A z ∩ U).card ≤ 1 := by
      have hsp := card_sdiff_add_card_inter (used c A z) U
      have h1 : used c A z \ U = used c A z ∩ F := by ext i; simp [U, F]
      rw [h1] at hsp; omega
    have hmiss : ∃ u ∈ U, u ∉ used c A z := by
      by_contra! hall
      have hsub : U ⊆ used c A z ∩ U := fun i hi => mem_inter.mpr ⟨hall i hi, hi⟩
      have hle := card_le_card hsub; change (used c A x).card ≤ _ at hle; omega
    obtain ⟨u, huU, huz⟩ := hmiss
    have hby_ge5 : 5 ≤ ∑ y ∈ Y, by_ y := by
      have hpt (y : V) (hy : y ∈ nb E z ∩ Y) : 1 ≤ by_ y := by
        obtain ⟨hyz, _⟩ := mem_inter.mp hy
        have hun := no_add hA hmin (mem_nb.mp hyz)
        have huy : u ∈ used c A y := (mem_union.mp (hun ▸ mem_univ u)).resolve_left huz
        exact card_pos.mpr ⟨u, mem_inter.mpr ⟨huy, huU⟩⟩
      calc 5 ≤ (nb E z ∩ Y).card := hdegY5 z hzZ
        _ = ∑ _y ∈ nb E z ∩ Y, 1 := by simp
        _ ≤ ∑ y ∈ nb E z ∩ Y, by_ y := sum_le_sum hpt
        _ ≤ ∑ y ∈ Y, by_ y := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => Nat.zero_le _
    change P.card ≤ 6 at hPle6
    omega

private lemma tc_csz_ge_two_of_rdeg7_ne {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    (hbal : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) (hux2 : (used c A x).card = 2)
    (hPle6 : (A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).card ≤ 6) :
    ∀ i ∈ tc c x, 2 ≤ csz c i := by
  intro i₀ hi₀
  by_contra! hlt2
  have hi₀_1 : csz c i₀ = 1 := by have := hpos i₀; omega
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z := P.biUnion fun p => p.1 \ Y
  have hF4 : F.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux2]
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  have hex3 : ∃ j3 ∈ F, csz c j3 = 3 := by
    by_contra! hno3
    have hle2 : ∀ j ∈ F, csz c j ≤ 2 := fun j hj => by have := hcsz3 j; have := hno3 j hj; omega
    have hlow7 := pair_cov_le_21 hL hM hY7 hle2 hF4
    have hPge := P_ge_sum_sdiff_cover hA hmin (F := F) Subset.rfl (by
      intro p hp
      obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
      refine ⟨y, ⟨hy, by simp [he]⟩, fun w ⟨hwY, hwp⟩ => ?_⟩
      rw [he] at hwp
      exact (show w = y ∨ w = z by simpa using hwp).resolve_right (fun e => hzY' (e ▸ hwY)))
    change ∑ j ∈ F, (Y \ cover c j).card ≤ P.card at hPge
    change P.card ≤ 6 at hPle6
    omega
  obtain ⟨j3, hj3F, hj3_3⟩ := hex3
  obtain ⟨B₀, hxB₀, hcB₀⟩ := mem_tc.mp hi₀
  have hB₀_card4 : B₀.1.card = 4 := by
    have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2
    have h4 : B₀.1.card ≤ 4 := QuadFrame.maxSize hL B₀.1 (QuadCore.subset hM (mem_filter.mp B₀.2).1)
    by_contra hne4
    have hB₀3 : B₀.1.card = 3 := by omega
    have hj3_not : j3 ∉ tc c x := fun h => (mem_sdiff.mp hj3F).2 (mem_union_left _ h)
    have := pigeonhole_triple_not_size3 hc hbal hxB₀ hB₀3 (hcB₀.symm ▸ hi₀_1) hj3_not
    omega
  have hB₀_sub : B₀.1.erase x ⊆ W := fun w hw => by
    obtain ⟨hwx, hwB⟩ := mem_erase.mp hw
    have hwY : w ∉ Y := fun h =>
      lin_disj_pair_triple hL hM hwx.symm hxB₀ hwB (mem_sdiff.mp (mem_nb.mp h)).1
    exact mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
  have hB₀_er3 : (B₀.1.erase x).card = 3 := by rw [card_erase_of_mem hxB₀, hB₀_card4]
  have hcov_B₀ (j : I) (hjF : j ∈ F) (hj3 : csz c j = 3) : B₀.1.erase x ⊆ cover c j := by
    have hhit : ∀ U ∈ cblk c j, (U.1 ∩ B₀.1.erase x).Nonempty := by
      intro U hU
      have hUj : c U = j := (mem_filter.mp hU).2
      obtain ⟨T, hT, hUT⟩ := rebalance_one hc hbal (T := U) (j := i₀) (by rw [hUj, hj3, hi₀_1])
      have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c i₀).card ≤ 1 by change csz c i₀ ≤ 1; omega)
        T hT B₀ (mem_filter.mpr ⟨mem_attach _ _, hcB₀⟩)
      subst hTB
      obtain ⟨v, hv⟩ := hUT
      obtain ⟨hvU, hvB⟩ := mem_inter.mp hv
      have hvx : v ≠ x := fun e => by
        subst e; exact (mem_sdiff.mp hjF).2 (mem_union_left _ (mem_tc.mpr ⟨U, hvU, hUj⟩))
      exact ⟨v, mem_inter.mpr ⟨hvU, mem_erase.mpr ⟨hvx, hvB⟩⟩⟩
    choose f hf using hhit
    have hsub : (cblk c j).image (fun U => if h : U ∈ cblk c j then f U h else x) ⊆ B₀.1.erase x := by
      intro v hv; obtain ⟨U, hU, rfl⟩ := mem_image.mp hv; rw [dif_pos hU]; exact (mem_inter.mp (hf U hU)).2
    have hinj : Set.InjOn (fun U => if h : U ∈ cblk c j then f U h else x) (cblk c j) := by
      intro U1 h1 U2 h2 heq
      have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      exact hc U1 U2 hne ⟨f U1 h1', mem_inter.mpr ⟨(mem_inter.mp (hf U1 h1')).1, heq ▸ (mem_inter.mp (hf U2 h2')).1⟩⟩
        ((mem_filter.mp h1').2.trans (mem_filter.mp h2').2.symm)
    have heq := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, hB₀_er3]; exact hj3.symm.le)
    intro v hv
    have hv' := heq ▸ hv
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hv'
    rw [dif_pos hU]
    exact mem_biUnion.mpr ⟨U, hU, (mem_inter.mp (hf U hU)).1⟩
  have hdisj_Z : Disjoint (B₀.1.erase x) Z := by
    rw [disjoint_left]; intro w hwB hwZ
    have htd2 : 2 ≤ td M w := by
      rw [← tc_card hc]
      have hij : i₀ ≠ j3 := fun e => (mem_sdiff.mp hj3F).2 (e ▸ mem_union_left _ hi₀)
      rw [← card_pair hij]
      refine card_le_card fun k hk => ?_
      rcases (show k = i₀ ∨ k = j3 by simpa using hk) with rfl | hk2
      · exact mem_tc.mpr ⟨B₀, (mem_erase.mp hwB).2, hcB₀⟩
      · rw [hk2]; exact mem_cover_iff.mp (hcov_B₀ j3 hj3F hj3_3 hwB)
    have hqd1 : 1 ≤ (M.filter fun b => b.card = 4 ∧ w ∈ b).card :=
      card_pos.mpr ⟨B₀.1, mem_filter.mpr ⟨(mem_filter.mp B₀.2).1, hB₀_card4, (mem_erase.mp hwB).2⟩⟩
    have hpd6 : pd M w ≤ 6 := by have := d_bound_quad hM w; omega
    obtain ⟨p, hp, hwp⟩ := mem_biUnion.mp hwZ
    obtain ⟨y, hy, z, _, he, hrz⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hwz : w = z := by
      have h1 := (mem_sdiff.mp hwp).1; rw [he] at h1
      exact (show w = y ∨ w = z by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hwp).2 (e ▸ hy))
    subst hwz
    have haz1 : 1 ≤ ac A w := card_pos.mpr ⟨p, mem_filter.mpr ⟨(mem_filter.mp hp).1, by simp [he]⟩⟩
    have hspw := residual_split hA w
    omega
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hZle1 : Z.card ≤ 1 := by
    have hle := card_le_card (union_subset hB₀_sub hZW)
    rw [card_union_of_disjoint hdisj_Z, hB₀_er3, hW4] at hle; omega
  have hPle3 : P.card ≤ 3 := by
    by_cases hZ0 : Z.card = 0
    · have hP0 : P.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
        obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
        have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
        have : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
        exact notMem_empty z (card_eq_zero.mp hZ0 ▸ this))
      omega
    · have hZ1 : Z.card = 1 := by omega
      obtain ⟨z, hZeq⟩ := card_eq_one.mp hZ1
      have hPsub : P ⊆ ai A z := fun p hp => by
        obtain ⟨y, hy, w, hwW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
        have hwY' : w ∉ Y := fun h => (mem_sdiff.mp hwW).2 (mem_insert_of_mem h)
        have hwz : w = z := mem_singleton.mp (hZeq ▸ mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hwY'⟩⟩)
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1, by simp [he, hwz]⟩
      have hrz : 6 ≤ rdeg M A z := by
        have hzZ : z ∈ Z := hZeq ▸ mem_singleton_self z
        obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hzZ
        obtain ⟨y, hy, w, _, he, hrw⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
        have hzw : z = w := by
          have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
          exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
        exact hzw ▸ hrw
      have hle : P.card ≤ ac A z := card_le_card hPsub
      have hspz := residual_split hA z
      have hpdz : pd M z ≤ 9 := by
        by_cases h : z = x0
        · subst h; omega
        · have := huniq z h; omega
      omega
  have hcov_le (j : I) (hjF : j ∈ F) :
      (Y ∩ cover c j).card ≤ (if csz c j = 1 then 3 else 6) +
        ((cblk c j).filter fun T => T.1.card = 4).card := by
    have hsum_blk : (cover c j).card = 3 * csz c j + ((cblk c j).filter fun T => T.1.card = 4).card := by
      have heq : (cover c j).card = ∑ b ∈ cblk c j, b.1.card := by
        have h := cover_inter_card_eq_sum hc j (univ : B)
        simpa only [univ_inter, inter_univ] using h
      rw [heq]
      have hpt (b : ↑(Triples M)) : b.1.card = 3 + if b.1.card = 4 then 1 else 0 := by
        have h3 := (mem_filter.mp b.2).2
        have h4 := QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1)
        split_ifs <;> omega
      calc ∑ b ∈ cblk c j, b.1.card = ∑ b ∈ cblk c j, (3 + if b.1.card = 4 then 1 else 0) :=
            sum_congr rfl fun b _ => hpt b
        _ = 3 * csz c j + ((cblk c j).filter fun T => T.1.card = 4).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]; rfl
    by_cases h3 : csz c j = 3
    · have hdisjY : Disjoint (Y ∩ cover c j) (B₀.1.erase x) :=
        disjoint_left.mpr fun w hw1 hw2 => (mem_sdiff.mp (hB₀_sub hw2)).2 (mem_insert_of_mem (mem_inter.mp hw1).1)
      have hsub : (Y ∩ cover c j) ∪ B₀.1.erase x ⊆ cover c j :=
        union_subset inter_subset_right (hcov_B₀ j hjF h3)
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisjY, hB₀_er3, hsum_blk, h3] at hle
      rw [if_neg (by omega)]; omega
    · have hle : (Y ∩ cover c j).card ≤ (cover c j).card := card_le_card inter_subset_right
      rw [hsum_blk] at hle
      have hc3 := hcsz3 j; have hc1 := hpos j
      split_ifs with h1 <;> omega
  let F3 := F.filter fun j => csz c j = 3
  let F1 := F.filter fun j => csz c j = 1
  let F2 := F.filter fun j => csz c j = 2
  have hqF_le : (∑ j ∈ F, ((cblk c j).filter fun T => T.1.card = 4).card) + 1 ≤
      (M.filter fun b => b.card = 4).card := by
    let QF := ((Triples M).attach.filter fun T => c T ∈ F ∧ T.1.card = 4).image Subtype.val
    have hB0_not : B₀.1 ∉ QF := fun h => by
      obtain ⟨T, hT, hTeq⟩ := mem_image.mp h
      have hTB : T = B₀ := Subtype.ext hTeq
      subst hTB; exact (mem_sdiff.mp (mem_filter.mp hT).2.1).2 (mem_union_left _ (hcB₀ ▸ hi₀))
    have hsub : insert B₀.1 QF ⊆ M.filter fun b => b.card = 4 := fun b hb => by
      rcases mem_insert.mp hb with rfl | hbQ
      · exact mem_filter.mpr ⟨(mem_filter.mp B₀.2).1, hB₀_card4⟩
      · obtain ⟨T, hT, rfl⟩ := mem_image.mp hbQ
        exact mem_filter.mpr ⟨(mem_filter.mp T.2).1, (mem_filter.mp hT).2.2⟩
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hB0_not, card_image_of_injOn (fun a _ b _ h => Subtype.ext h)] at hle
    have hsum_eq : ∑ j ∈ F, ((cblk c j).filter fun T => T.1.card = 4).card =
        ((Triples M).attach.filter fun T => c T ∈ F ∧ T.1.card = 4).card := by
      have hun : (Triples M).attach.filter (fun T => c T ∈ F ∧ T.1.card = 4) =
          F.biUnion fun j => (cblk c j).filter fun T => T.1.card = 4 := by
        ext T; simp [cblk]
      rw [hun, card_biUnion (fun a _ b _ hab => by
        change Disjoint _ _; rw [disjoint_left]; intro T h1 h2
        exact hab ((mem_filter.mp (mem_filter.mp h1).1).2.symm.trans (mem_filter.mp (mem_filter.mp h2).1).2))]
    omega
  have hcov_sum_le24 : ∑ j ∈ F, (Y ∩ cover c j).card ≤ 24 := by
    have hsum1 := sum_le_sum hcov_le
    rw [sum_add_distrib] at hsum1
    have hF1_sum : ∑ j ∈ F, (if csz c j = 1 then 3 else 6) = 24 - 3 * F1.card := by
      have hpt (j : I) : (if csz c j = 1 then 3 else 6) + (if csz c j = 1 then 3 else 0) = 6 := by
        split_ifs <;> omega
      have hs := sum_congr rfl fun j (_ : j ∈ F) => hpt j
      rw [sum_add_distrib, sum_const, smul_eq_mul, hF4] at hs
      have h3 : ∑ j ∈ F, (if csz c j = 1 then 3 else 0) = 3 * F1.card := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      omega
    have hbud := large_quad_budget hL hM
    have htot := sum_csz_eq c
    have hm_ge : 2 + ∑ j ∈ F, csz c j ≤ (Triples M).card := by
      have hU2 : (used c A x).card = 2 := hux2
      have hsp := sum_sdiff (subset_univ F) (f := csz c)
      have hcomp : (univ : Finset I) \ F = used c A x := by ext j; simp [F]
      rw [hcomp] at hsp
      have hUge2 : 2 ≤ ∑ j ∈ used c A x, csz c j := by
        calc 2 = ∑ _j ∈ used c A x, 1 := by rw [sum_const, smul_eq_mul, hU2, mul_one]
          _ ≤ ∑ j ∈ used c A x, csz c j := sum_le_sum fun j _ => hpos j
      change (∑ j ∈ used c A x, csz c j) + ∑ j ∈ F, csz c j = ∑ j : I, csz c j at hsp
      omega
    set qF := ∑ j ∈ F, ((cblk c j).filter fun T => T.1.card = 4).card
    by_cases hqF0 : qF = 0
    · omega
    · by_cases hF1_pos : 1 ≤ F1.card
      · by_cases hqF2 : qF ≤ 3
        · omega
        ·
          have hFsum : 6 ≤ ∑ j ∈ F, csz c j := by
            rw [← add_sum_erase F (csz c) hj3F]
            have h3 : 3 ≤ ∑ j ∈ F.erase j3, csz c j := by
              calc 3 = ∑ _j ∈ F.erase j3, 1 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hj3F, hF4, mul_one]
                _ ≤ ∑ j ∈ F.erase j3, csz c j := sum_le_sum fun j _ => hpos j
            omega
          omega
      ·
        have hFge2 : ∀ j ∈ F, 2 ≤ csz c j := fun j hj => by
          have hne1 : csz c j ≠ 1 := fun e => by
            have : 0 < F1.card := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, e⟩⟩; omega
          have := hpos j; omega
        have hF3_pos : 1 ≤ F3.card := card_pos.mpr ⟨j3, mem_filter.mpr ⟨hj3F, hj3_3⟩⟩
        have hFsum : 8 + F3.card ≤ ∑ j ∈ F, csz c j := by
          have hpt (j : I) (hj : j ∈ F) : 2 + (if csz c j = 3 then 1 else 0) ≤ csz c j := by
            have := hFge2 j hj; split_ifs with h3 <;> omega
          have hs := sum_le_sum hpt
          rw [sum_add_distrib, sum_const, smul_eq_mul, hF4, sum_boole, Nat.cast_id] at hs
          exact hs
        by_cases hF3_1 : F3.card = 1
        ·
          rw [← add_sum_erase F (fun j => (Y ∩ cover c j).card) hj3F]
          have h16 := pair_cov_le_16 hL hM hY7 (c := c) (F := F.erase j3) (fun j hj => by
            have hjF := (mem_erase.mp hj).2; have hne := (mem_erase.mp hj).1
            have hc3 := hcsz3 j
            by_contra! hge3
            have hj3' : j ∈ F3 := mem_filter.mpr ⟨hjF, by omega⟩
            have : j = j3 := Finset.card_le_one.mp (by omega) j hj3' j3 (mem_filter.mpr ⟨hj3F, hj3_3⟩)
            exact hne this) (by rw [card_erase_of_mem hj3F, hF4])
          have hj3_7 : (Y ∩ cover c j3).card ≤ 7 := (card_le_card inter_subset_left).trans hY7.le
          omega
        ·
          have hF3_2 : F3.card = 2 := by omega
          have hqF_1 : qF = 1 := by omega
          have hF2_card : (F \ F3).card = 2 := by
            rw [card_sdiff_of_subset (filter_subset _ _), hF4, hF3_2]
          obtain ⟨a, b, hab, hF2eq⟩ := card_eq_two.mp hF2_card
          have haF : a ∈ F := (mem_sdiff.mp (hF2eq ▸ mem_insert_self a {b})).1
          have hbF : b ∈ F := (mem_sdiff.mp (hF2eq ▸ mem_insert_of_mem (mem_singleton_self b))).1
          have ha2 : csz c a ≤ 2 := by
            have hn : a ∉ F3 := (mem_sdiff.mp (hF2eq ▸ mem_insert_self a {b})).2
            have := hcsz3 a; by_contra! h; exact hn (mem_filter.mpr ⟨haF, by omega⟩)
          have hb2 : csz c b ≤ 2 := by
            have hn : b ∉ F3 := (mem_sdiff.mp (hF2eq ▸ mem_insert_of_mem (mem_singleton_self b))).2
            have := hcsz3 b; by_contra! h; exact hn (mem_filter.mpr ⟨hbF, by omega⟩)
          have hab11 : (Y ∩ cover c a).card + (Y ∩ cover c b).card ≤ 11 := by
            have h4 := cover_inter_le_four hL hM ha2 hb2 hab
            have hun : (Y ∩ cover c a) ∪ (Y ∩ cover c b) ⊆ Y := union_subset inter_subset_left inter_subset_left
            have hint : (Y ∩ cover c a) ∩ (Y ∩ cover c b) ⊆ cover c a ∩ cover c b := fun v hv =>
              mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2, (mem_inter.mp (mem_inter.mp hv).2).2⟩
            have hcu := card_union_add_card_inter (Y ∩ cover c a) (Y ∩ cover c b)
            have hle1 := (card_le_card hun).trans hY7.le
            have hle2 := (card_le_card hint).trans h4
            omega
          have hF3_13 : ∑ j ∈ F3, (Y ∩ cover c j).card ≤ 13 := by
            have h1 : ∑ j ∈ F3, (Y ∩ cover c j).card ≤
                ∑ j ∈ F3, (6 + ((cblk c j).filter fun T => T.1.card = 4).card) := by
              refine sum_le_sum fun j hj => ?_
              have hjF := (mem_filter.mp hj).1; have hj3' := (mem_filter.mp hj).2
              have hcl := hcov_le j hjF; rw [if_neg (by omega)] at hcl; exact hcl
            rw [sum_add_distrib, sum_const, smul_eq_mul, hF3_2] at h1
            have hqle : ∑ j ∈ F3, ((cblk c j).filter fun T => T.1.card = 4).card ≤ qF :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
            omega
          rw [← sum_sdiff (filter_subset (fun j => csz c j = 3) F), hF2eq, sum_pair hab]
          change (Y ∩ cover c a).card + (Y ∩ cover c b).card + ∑ j ∈ F3, (Y ∩ cover c j).card ≤ 24
          omega
  have htotY : (∑ j ∈ F, (Y \ cover c j).card) + (∑ j ∈ F, (Y ∩ cover c j).card) = 28 := by
    rw [← sum_add_distrib]
    calc ∑ j ∈ F, ((Y \ cover c j).card + (Y ∩ cover c j).card)
        = ∑ _j ∈ F, 7 := sum_congr rfl fun j _ => by rw [card_sdiff_add_card_inter, hY7]
      _ = 28 := by rw [sum_const, smul_eq_mul, hF4]
  have hPge := P_ge_sum_sdiff_cover hA hmin (F := F) Subset.rfl (by
    intro p hp
    obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
    refine ⟨y, ⟨hy, by simp [he]⟩, fun w ⟨hwY, hwp⟩ => ?_⟩
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_right (fun e => hzY' (e ▸ hwY)))
  change ∑ j ∈ F, (Y \ cover c j).card ≤ P.card at hPge
  omega

private lemma rdeg7_ne_mass_PY {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) (hux2 : (used c A x).card = 2)
    (Hextra : Finset (Triples M))
    (hHdisj : ∀ b ∈ Hextra, c b ∈ used c A x) :
    ((Pairs M).filter fun e => e ⊆ nb (remaining M A) x).card +
      (∑ b ∈ Hextra, (b.1 ∩ nb (remaining M A) x).card.choose 2) + 35 ≤
      2 * (A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
        (p.1 ∩ nb (remaining M A) x).Nonempty).card +
      3 * ((Triples M).attach.filter fun b => c b ∈ (univ : Finset I) \ used c A x).card := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  let Y := nb E x
  let F := (univ : Finset I) \ used c A x
  let R := (Triples M).attach.filter fun b => c b ∈ F
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hF4 : F.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux2]
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hdisj : Disjoint R Hextra := disjoint_left.mpr fun b hbR hbH =>
    (mem_sdiff.mp (mem_filter.mp hbR).2).2 (hHdisj b hbH)
  have hPY := pairs_in_Y_le_of_mass hL hM (R ∪ Hextra) Y
  rw [hY7, show Nat.choose 7 2 = 21 by decide, sum_union hdisj] at hPY
  have hpt (b : ↑(Triples M)) (_ : b ∈ R) :
      2 * (b.1 ∩ Y).card ≤ (b.1 ∩ Y).card.choose 2 + 3 := by
    have h4 : (b.1 ∩ Y).card ≤ 4 :=
      (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1))
    set k := (b.1 ∩ Y).card
    interval_cases k <;> decide
  have hRsum : 2 * ∑ b ∈ R, (b.1 ∩ Y).card ≤ (∑ b ∈ R, (b.1 ∩ Y).card.choose 2) + 3 * R.card := by
    have hs := sum_le_sum hpt
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm R.card 3] at hs
    exact hs
  have hReq := (sum_cover_inter_le_mass hL hM hc F Y).2.1
  change ∑ b ∈ R, (b.1 ∩ Y).card = ∑ i ∈ F, (Y ∩ cover c i).card at hReq
  have htotY : (∑ i ∈ F, (Y \ cover c i).card) + (∑ i ∈ F, (Y ∩ cover c i).card) = 28 := by
    rw [← sum_add_distrib]
    calc ∑ i ∈ F, ((Y \ cover c i).card + (Y ∩ cover c i).card)
        = ∑ _i ∈ F, 7 := sum_congr rfl fun i _ => by rw [card_sdiff_add_card_inter, hY7]
      _ = 28 := by rw [sum_const, smul_eq_mul, hF4]
  have hPge := P_ge_sum_sdiff_cover hA hmin (F := F) Subset.rfl (by
    intro p hp
    obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
    refine ⟨y, ⟨hy, by simp [he]⟩, fun w ⟨hwY, hwp⟩ => ?_⟩
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_right (fun e => hzY' (e ▸ hwY)))
  change ∑ i ∈ F, (Y \ cover c i).card ≤ P.card at hPge
  change ((Pairs M).filter fun e => e ⊆ Y).card + (∑ b ∈ Hextra, (b.1 ∩ Y).card.choose 2) + 35 ≤
    2 * P.card + 3 * R.card
  omega

private lemma no_rdeg7_ne_no_x0_in_Z {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) (hux2 : (used c A x).card = 2)
    (htc2 : ∀ i ∈ tc c x, 2 ≤ csz c i)
    (hx0Y : x0 ∉ nb (remaining M A) x)
    (hx0Z : x0 ∉ (A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x)
    (hZle3 : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x).card ≤ 3) :
    False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let U := used c A x
  let R := (Triples M).attach.filter fun b => c b ∈ F
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z := P.biUnion fun p => p.1 \ Y
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  change x0 ∉ Y at hx0Y
  change x0 ∉ Z at hx0Z
  have hx0W : x0 ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hxx0.symm, hx0Y]⟩
  have hxZ : x ∉ Z := fun h => (mem_sdiff.mp (hZW h)).2 (mem_insert_self _ _)
  have hmass := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 ∅ (by simp)
  simp only [sum_empty, add_zero] at hmass
  change ((Pairs M).filter fun e => e ⊆ Y).card + 35 ≤ 2 * P.card + 3 * R.card at hmass
  have htdx1 : 1 ≤ td M x := by
    have hsp := residual_split hA x; have huc := used_card hc hA x; have hpd := huniq x hxx0; omega
  have hsumU3 : 3 ≤ ∑ i ∈ U, csz c i := by
    obtain ⟨i0, hi0⟩ := card_pos.mp (show 0 < (tc c x).card by rw [tc_card hc]; omega)
    have hi0U : i0 ∈ U := mem_union_left _ hi0
    have h2 : 2 ≤ csz c i0 := htc2 i0 hi0
    rw [← add_sum_erase U (csz c) hi0U]
    have h1 : 1 ≤ ∑ i ∈ U.erase i0, csz c i := by
      calc 1 = ∑ _i ∈ U.erase i0, 1 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi0U, hux2, mul_one]
        _ ≤ ∑ i ∈ U.erase i0, csz c i := sum_le_sum fun i _ => hpos i
    omega
  have hm_eq : R.card + ∑ i ∈ U, csz c i = (Triples M).card := by
    have hReq : R.card = ∑ j ∈ F, csz c j := by
      have heq : R = F.biUnion (cblk c) := by ext b; simp [R, cblk]
      rw [heq, card_biUnion (fun a _ b _ hab => by
        change Disjoint (cblk c a) (cblk c b)
        rw [disjoint_left]; intro T hTa hTb
        exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    have hsp := sum_sdiff (subset_univ F) (f := csz c)
    have hcomp : (univ : Finset I) \ F = U := by ext j; simp [F, U]
    rw [hcomp] at hsp
    have htot := sum_csz_eq c
    change (∑ j ∈ U, csz c j) + ∑ j ∈ F, csz c j = ∑ j : I, csz c j at hsp
    omega
  have hlc := large_count hL hM
  have hR10 : R.card ≤ 10 := by omega
  have hPge3 : 3 ≤ P.card := by omega
  have hpz_sum : P.card = ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card := by
    have hun : P = Z.biUnion fun z => P.filter fun p => z ∈ p.1 := by
      ext p; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hp => by
        obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
        have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
        exact ⟨z, mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩, hp, by simp [he]⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    conv_lhs => rw [hun]
    rw [card_biUnion (fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro p hpa hpb
      obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hpa).1
      have haY : a ∉ Y := fun h => (mem_sdiff.mp (hZW ha)).2 (mem_insert_of_mem h)
      have hbY : b ∉ Y := fun h => (mem_sdiff.mp (hZW hb)).2 (mem_insert_of_mem h)
      have hae : a ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpa).2
      have hbe : b ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpb).2
      have haz : a = z := (show a = y ∨ a = z by simpa using hae).resolve_left (fun e => haY (e ▸ hy))
      have hbz : b = z := (show b = y ∨ b = z by simpa using hbe).resolve_left (fun e => hbY (e ▸ hy))
      exact hab (haz.trans hbz.symm))]
  have hz_pd (z : V) (hz : z ∈ Z) :
      6 + (P.filter fun p => z ∈ p.1).card ≤ pd M z ∧ (P.filter fun p => z ∈ p.1).card ≤ 2 := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, _, he, hrw⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hsub : P.filter (fun q => z ∈ q.1) ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    have hle : (P.filter fun q => z ∈ q.1).card ≤ ac A z := card_le_card hsub
    have hspz := residual_split hA z
    have hzx0 : z ≠ x0 := fun e => hx0Z (e ▸ hz)
    have hpdz := huniq z hzx0
    omega
  have hP_le_2Z : P.card ≤ 2 * Z.card := by
    rw [hpz_sum]
    calc ∑ z ∈ Z, (P.filter fun p => z ∈ p.1).card
        ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => (hz_pd z hz).2
      _ = 2 * Z.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hZge2 : 2 ≤ Z.card := by omega
  let Wsub := insert x0 Z
  let Ssub := insert x Wsub
  have hxWsub : x ∉ Wsub := by simp [Wsub, hxx0, hxZ]
  have hWsub_card : Wsub.card = Z.card + 1 := card_insert_of_notMem hx0Z
  have hsum_Ssub : 7 + ac A x + 9 + 6 * Z.card + P.card ≤ ∑ v ∈ Ssub, pd M v := by
    rw [sum_insert hxWsub, sum_insert hx0Z]
    have hspx := residual_split hA x
    have hZsum : 6 * Z.card + P.card ≤ ∑ z ∈ Z, pd M z := by
      have h1 := sum_le_sum fun z hz => (hz_pd z hz).1
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm Z.card 6, ← hpz_sum] at h1; exact h1
    omega
  have hP_Ssub_le : ((Pairs M).filter fun e => e ⊆ Ssub).card ≤ ac A x + Wsub.card.choose 2 := by
    let P1 := ((Pairs M).filter fun e => e ⊆ Ssub).filter fun e => x ∈ e
    let P2 := ((Pairs M).filter fun e => e ⊆ Ssub).filter fun e => x ∉ e
    have hsp := card_filter_add_card_filter_not (s := (Pairs M).filter fun e => e ⊆ Ssub) (p := fun e => x ∈ e)
    have hP1 : P1.card ≤ ac A x := by
      have hsub : P1 ⊆ (ai A x).image Prod.fst := fun e he => by
        obtain ⟨heP, hxe⟩ := mem_filter.mp he
        obtain ⟨hePairs, heS⟩ := mem_filter.mp heP
        by_cases heE : e ∈ E
        · obtain ⟨w, hwx, hew⟩ := ends (pair2 hePairs) hxe
          have hwY : w ∈ Y := mem_nb.mpr (hew ▸ heE)
          have hwS : w ∈ Ssub := heS (by simp [hew])
          rcases mem_insert.mp hwS with rfl | hwW
          · exact (hwx rfl).elim
          · rcases mem_insert.mp hwW with rfl | hwZ
            · exact (hx0Y hwY).elim
            · exact ((mem_sdiff.mp (hZW hwZ)).2 (mem_insert_of_mem hwY)).elim
        · have heA : e ∈ A.image Prod.fst := by
            by_contra hnot; exact heE (mem_sdiff.mpr ⟨hePairs, hnot⟩)
          obtain ⟨p, hpA, rfl⟩ := mem_image.mp heA
          exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hpA, hxe⟩, rfl⟩
      exact (card_le_card hsub).trans card_image_le
    have hP2 : P2.card ≤ Wsub.card.choose 2 := by
      have hsub : P2 ⊆ Wsub.powersetCard 2 := fun e he => by
        obtain ⟨heP, hxne⟩ := mem_filter.mp he
        obtain ⟨hePairs, heS⟩ := mem_filter.mp heP
        refine mem_powersetCard.mpr ⟨fun v hv => ?_, pair2 hePairs⟩
        exact (mem_insert.mp (heS hv)).resolve_left (fun h => hxne (h ▸ hv))
      exact (card_le_card hsub).trans (by rw [card_powersetCard])
    change P1.card + P2.card = _ at hsp
    omega
  have hspd := sum_pd_le hL hM
  change Z.card ≤ 3 at hZle3
  rcases (show Z.card = 2 ∨ Z.card = 3 by omega) with hZ2 | hZ3
  · rw [hZ2] at hWsub_card hP_le_2Z hsum_Ssub
    rw [hWsub_card, show Nat.choose 3 2 = 3 by decide] at hP_Ssub_le
    have hid := sum_pd_subset_le M Ssub hP_Ssub_le
    omega
  · rw [hZ3] at hWsub_card hP_le_2Z hsum_Ssub
    rw [hWsub_card, show Nat.choose 4 2 = 6 by decide] at hP_Ssub_le
    have hid := sum_pd_subset_le M Ssub hP_Ssub_le
    omega

private lemma no_rdeg7_ne_Z1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    (hbal : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) (hux2 : (used c A x).card = 2)
    (htc2 : ∀ i ∈ tc c x, 2 ≤ csz c i)
    (hx0Y : x0 ∉ nb (remaining M A) x)
    (hZ1 : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x).card = 1) :
    False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let U := used c A x
  let R := (Triples M).attach.filter fun b => c b ∈ F
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z := P.biUnion fun p => p.1 \ Y
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hx0Z : x0 ∈ Z := by
    by_contra hnot
    exact no_rdeg7_ne_no_x0_in_Z hL hM hx0_pd huniq hc hpos hA hmin hxx0 hrx7 hux2 htc2 hx0Y hnot (by omega)
  have hZeq : Z = {x0} := by
    change Z.card = 1 at hZ1
    obtain ⟨z, hz⟩ := card_eq_one.mp hZ1
    have := mem_singleton.mp (hz ▸ hx0Z); subst this; exact hz
  have hx0W : x0 ∈ W := hZW hx0Z
  have hPsub : P ⊆ ai A x0 := fun p hp => by
    obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
    have hzx0 : z = x0 := mem_singleton.mp (hZeq ▸ mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩)
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, by simp [he, hzx0]⟩
  have hr0_ge6 : 6 ≤ rdeg M A x0 := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hx0Z
    obtain ⟨y, hy, w, _, he, hrw⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : x0 = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show x0 = y ∨ x0 = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hrw
  have hP_le_ac0 : P.card ≤ ac A x0 := card_le_card hPsub
  have hspx0 := residual_split hA x0
  have htdx1 : 1 ≤ td M x := by
    have hsp := residual_split hA x; have huc := used_card hc hA x; have hpd := huniq x hxx0; omega
  have hsumU3 : 3 ≤ ∑ i ∈ U, csz c i := by
    obtain ⟨i0, hi0⟩ := card_pos.mp (show 0 < (tc c x).card by rw [tc_card hc]; omega)
    have hi0U : i0 ∈ U := mem_union_left _ hi0
    have h2 : 2 ≤ csz c i0 := htc2 i0 hi0
    rw [← add_sum_erase U (csz c) hi0U]
    have h1 : 1 ≤ ∑ i ∈ U.erase i0, csz c i := by
      calc 1 = ∑ _i ∈ U.erase i0, 1 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi0U, hux2, mul_one]
        _ ≤ ∑ i ∈ U.erase i0, csz c i := sum_le_sum fun i _ => hpos i
    omega
  have hm_eq : R.card + ∑ i ∈ U, csz c i = (Triples M).card := by
    have hReq : R.card = ∑ j ∈ F, csz c j := by
      have heq : R = F.biUnion (cblk c) := by ext b; simp [R, cblk]
      rw [heq, card_biUnion (fun a _ b _ hab => by
        change Disjoint (cblk c a) (cblk c b)
        rw [disjoint_left]; intro T hTa hTb
        exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    have hsp := sum_sdiff (subset_univ F) (f := csz c)
    have hcomp : (univ : Finset I) \ F = U := by ext j; simp [F, U]
    rw [hcomp] at hsp
    have htot := sum_csz_eq c
    change (∑ j ∈ U, csz c j) + ∑ j ∈ F, csz c j = ∑ j : I, csz c j at hsp
    omega
  have hlc := large_count hL hM
  have hmass0 := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 ∅ (by simp)
  simp only [sum_empty, add_zero] at hmass0
  change ((Pairs M).filter fun e => e ⊆ Y).card + 35 ≤ 2 * P.card + 3 * R.card at hmass0
  have hP3 : P.card = 3 := by omega
  have hR10 : R.card = 10 := by omega
  have hsumU_eq3 : ∑ i ∈ U, csz c i = 3 := by omega
  have hac0_3 : ac A x0 = 3 := by omega
  have hr0_6 : rdeg M A x0 = 6 := by omega
  have hPeq_ai0 : P = ai A x0 := eq_of_subset_of_card_le hPsub (by change ac A x0 ≤ P.card; omega)
  obtain ⟨c1, hc1tc⟩ := card_pos.mp (show 0 < (tc c x).card by rw [tc_card hc]; omega)
  have hc1U : c1 ∈ U := mem_union_left _ hc1tc
  have hc1_ge2 : 2 ≤ csz c c1 := htc2 c1 hc1tc
  have hUer1 : (U.erase c1).card = 1 := by rw [card_erase_of_mem hc1U, hux2]
  obtain ⟨c0, hUer_eq⟩ := card_eq_one.mp hUer1
  have hc0U : c0 ∈ U := (mem_erase.mp (hUer_eq ▸ mem_singleton_self c0)).2
  have hc01 : c0 ≠ c1 := (mem_erase.mp (hUer_eq ▸ mem_singleton_self c0)).1
  have hc0_1 : csz c c0 = 1 := by
    have hsp := add_sum_erase U (csz c) hc1U
    rw [hUer_eq, sum_singleton] at hsp
    have := hpos c0; omega
  have hc1_2 : csz c c1 = 2 := by
    have hsp := add_sum_erase U (csz c) hc1U
    rw [hUer_eq, sum_singleton] at hsp; omega
  have hc0_not_tc : c0 ∉ tc c x := fun h => by have := htc2 c0 h; omega
  have hc0_pc : c0 ∈ pc A x := (mem_union.mp hc0U).resolve_left hc0_not_tc
  obtain ⟨px, hpxA, hxpx, hpxc0⟩ := mem_pc.mp hc0_pc
  obtain ⟨w0, hxw0, hpx_eq⟩ := ends (pair2 (hA.1 px hpxA).1) hxpx
  have hw0Y : w0 ∉ Y := fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨px, hpxA, hpx_eq⟩)
  have hw0W : w0 ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hxw0, hw0Y]⟩
  have hw0x0 : w0 ≠ x0 := fun e => by
    have hpx_ai : px ∈ ai A x0 := mem_filter.mpr ⟨hpxA, e ▸ by simp [hpx_eq]⟩
    rw [← hPeq_ai0] at hpx_ai
    exact (mem_sdiff.mp (mem_filter.mp hpx_ai).2.1).2 (hpxc0 ▸ hc0U)
  obtain ⟨B₀, hB₀_eq⟩ := card_eq_one.mp hc0_1
  have hB₀_mem : B₀ ∈ cblk c c0 := hB₀_eq ▸ mem_singleton_self B₀
  have hB₀_c : c B₀ = c0 := (mem_filter.mp hB₀_mem).2
  have hcov_c0 : cover c c0 = B₀.1 := by
    ext v; simp [cover, hB₀_eq]
  have hxB₀ : x ∉ B₀.1 := fun h => disjoint_left.mp ((hA.1 px hpxA).2 B₀ (hB₀_c.trans hpxc0.symm)) h hxpx
  have hw0B₀ : w0 ∉ B₀.1 := fun h =>
    disjoint_left.mp ((hA.1 px hpxA).2 B₀ (hB₀_c.trans hpxc0.symm)) h (by simp [hpx_eq])
  have hex_j3 : ∃ j3 ∈ F, csz c j3 = 3 := by
    by_contra! hle2
    have hF4 : F.card = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux2]
    have hReq : R.card = ∑ j ∈ F, csz c j := by
      have heq : R = F.biUnion (cblk c) := by ext b; simp [R, cblk]
      rw [heq, card_biUnion (fun a _ b _ hab => by
        change Disjoint (cblk c a) (cblk c b)
        rw [disjoint_left]; intro T hTa hTb
        exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    have h8 : ∑ j ∈ F, csz c j ≤ 8 := by
      calc ∑ j ∈ F, csz c j ≤ ∑ _j ∈ F, 2 := sum_le_sum fun j hj => by have := hcsz3 j; have := hle2 j hj; omega
        _ = 8 := by rw [sum_const, smul_eq_mul, hF4]
    omega
  have hc0_not_used0 : c0 ∉ used c A x0 := by
    intro hc0u
    rcases mem_union.mp hc0u with ht | hp
    · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
      have hqd0 : (M.filter fun b => b.card = 4 ∧ x0 ∈ b).card = 0 := by
        have h1 := d_bound_quad hM x0
        have htd1 : 1 ≤ td M x0 := by
          rw [← tc_card hc]; exact card_pos.mpr ⟨c0, ht⟩
        omega
      have hT3 : T.1.card = 3 := by
        have h3 := (mem_filter.mp T.2).2
        have h4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
        by_contra hne3
        have hT4 : T.1.card = 4 := by omega
        have : 0 < (M.filter fun b => b.card = 4 ∧ x0 ∈ b).card :=
          card_pos.mpr ⟨T.1, mem_filter.mpr ⟨(mem_filter.mp T.2).1, hT4, hx0T⟩⟩
        omega
      obtain ⟨j3, hj3F, hj3_3⟩ := hex_j3
      have hj3_not : j3 ∉ tc c x0 := fun h => by
        have htd2 : 2 ≤ td M x0 := by
          rw [← tc_card hc]
          have hne : c0 ≠ j3 := fun e => (mem_sdiff.mp hj3F).2 (e ▸ hc0U)
          rw [← card_pair hne]
          exact card_le_card fun k hk => by rcases (show k = c0 ∨ k = j3 by simpa using hk) with rfl | rfl <;> assumption
        have := d_bound hM x0; omega
      have := pigeonhole_triple_not_size3 hc hbal hx0T hT3 (hTc0.symm ▸ hc0_1) hj3_not
      omega
    · obtain ⟨p, hpA, hx0p, hpc0⟩ := mem_pc.mp hp
      have hpP : p ∈ P := hPeq_ai0.symm ▸ mem_filter.mpr ⟨hpA, hx0p⟩
      exact (mem_sdiff.mp (mem_filter.mp hpP).2.1).2 (hpc0 ▸ hc0U)
  let PY := (Pairs M).filter fun e => e ⊆ Y
  let W2 := (W.erase x0).erase w0
  have hW2_card : W2.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hw0x0, hw0W⟩), card_erase_of_mem hx0W, hW4]
  let Bok := W2 \ B₀.1
  have hB₀_sub : B₀.1 ⊆ (B₀.1 ∩ Y) ∪ (B₀.1 ∩ W2) := fun v hv => by
    by_cases hvY : v ∈ Y
    · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
    · have hvx : v ≠ x := fun e => hxB₀ (e ▸ hv)
      have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
      have hvx0 : v ≠ x0 := fun e => hc0_not_used0 (mem_union_left _ (mem_tc.mpr ⟨B₀, e ▸ hv, hB₀_c⟩))
      have hvw0 : v ≠ w0 := fun e => hw0B₀ (e ▸ hv)
      exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvx0, hvW⟩⟩⟩)
  have hB₀_ge3 : 3 ≤ (B₀.1 ∩ Y).card + (B₀.1 ∩ W2).card := by
    have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2
    have hle := (card_le_card hB₀_sub).trans (card_union_le _ _)
    omega
  have hBok_card : Bok.card + (B₀.1 ∩ W2).card = 2 := by
    have h := card_sdiff_add_card_inter W2 B₀.1
    rw [inter_comm] at h; rw [hW2_card] at h; exact h
  have hS₂_bound : (nb E x0 ∩ Y).card ≤ (B₀.1 ∩ Y).card + 2 * PY.card + Bok.card := by
    have h := color_cover_Y_bound hA c0 Y (nb E x0 ∩ Y) Bok inter_subset_right
      (fun y hy => by
        have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
        exact (mem_union.mp (hun ▸ mem_univ c0)).resolve_left hc0_not_used0)
      (fun p hpA hpc0 y hyp hyY v hvp hvy hvY => by
        have hvx : v ≠ x := fun e => by
          have hpeq : p = px := by
            by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) hxpx
          rw [hpeq, hpx_eq] at hyp
          rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl
          · exact hxY hyY
          · exact hw0Y hyY
        have hvw0 : v ≠ w0 := fun e => by
          have hpeq : p = px := by
            by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) (by simp [hpx_eq])
          rw [hpeq, hpx_eq] at hyp
          rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl
          · exact hxY hyY
          · exact hw0Y hyY
        have hvx0 : v ≠ x0 := fun e => hc0_not_used0 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp, hpc0⟩))
        have hvB₀ : v ∉ B₀.1 := fun h => disjoint_left.mp ((hA.1 p hpA).2 B₀ (hB₀_c.trans hpc0.symm)) h hvp
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvx0, hvW⟩⟩, hvB₀⟩)
    rw [hcov_c0, inter_comm Y B₀.1] at h
    exact h
  have hmass_B₀ := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 {B₀} (by
    intro b hb; rw [mem_singleton.mp hb, hB₀_c]; exact hc0U)
  rw [sum_singleton] at hmass_B₀
  change PY.card + (B₀.1 ∩ Y).card.choose 2 + 35 ≤ 2 * P.card + 3 * R.card at hmass_B₀
  have hB₀Y_le2 : (B₀.1 ∩ Y).card ≤ 2 := by
    by_contra! hge3
    have hc3 : 3 ≤ (B₀.1 ∩ Y).card.choose 2 := by
      have := Nat.choose_le_choose 2 hge3; exact (show 3 = Nat.choose 3 2 by decide) ▸ this
    omega
  have hdeg0_split : 6 ≤ (nb E x0 ∩ Y).card + (nb E x0 ∩ W.erase x0).card := by
    have hsub : nb E x0 ⊆ (nb E x0 ∩ Y) ∪ (nb E x0 ∩ W.erase x0) := fun v hv => by
      by_cases hvY : v ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx : v ≠ x := fun e => by
          subst e; have h := mem_nb.mp hv; rw [pair_comm] at h; exact hx0Y (mem_nb.mpr h)
        have hvx0 : v ≠ x0 := fun e => not_self_nb x0 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hv))).1)
        exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [nb_card hrem2] at hle; change rdeg M A x0 ≤ _ at hle; omega
  have hW_er3 : (W.erase x0).card = 3 := by rw [card_erase_of_mem hx0W, hW4]
  by_cases hY4 : 4 ≤ (nb E x0 ∩ Y).card
  · set kY := (B₀.1 ∩ Y).card
    interval_cases kY
    · omega
    · omega
    · rw [show Nat.choose 2 2 = 1 by decide] at hmass_B₀; omega
  · have hY3 : (nb E x0 ∩ Y).card = 3 := by
      have : (nb E x0 ∩ W.erase x0).card ≤ 3 := (card_le_card inter_subset_right).trans hW_er3.le
      omega
    have hW_all : W.erase x0 ⊆ nb E x0 := by
      have hge3 : 3 ≤ (nb E x0 ∩ W.erase x0).card := by omega
      have heq := eq_of_subset_of_card_le (inter_subset_right (s₁ := nb E x0) (s₂ := W.erase x0)) (by omega)
      intro w hw; exact (mem_inter.mp (heq ▸ hw)).1
    have htd0 : td M x0 = 0 := by
      by_contra hne0
      obtain ⟨T, hx0T⟩ := card_pos.mp (show 0 < ((Triples M).filter fun t => x0 ∈ t).card by
        change 0 < td M x0; omega)
      obtain ⟨hTM, hx0in⟩ := mem_filter.mp hx0T
      let Np := nb (Pairs M) x0
      have hNp9 : Np.card = 9 := by rw [nb_card (fun _ he => pair2 he)]; exact hx0_pd
      have hx_not_Np : x ∉ Np := fun h => by
        have hpx0 : ({x0, x} : B) ∈ Pairs M := mem_nb.mp h
        by_cases hE : ({x0, x} : B) ∈ E
        · rw [pair_comm] at hE; exact hx0Y (mem_nb.mpr hE)
        · have hA_in : ({x0, x} : B) ∈ A.image Prod.fst := by
            by_contra hnot; exact hE (mem_sdiff.mpr ⟨hpx0, hnot⟩)
          obtain ⟨q, hqA, hqe⟩ := mem_image.mp hA_in
          have hqP : q ∈ P := hPeq_ai0.symm ▸ mem_filter.mpr ⟨hqA, by simp [hqe]⟩
          obtain ⟨y, hy, z, hzW, hqyz, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hqP
          have hxz : x ∈ ({y, z} : B) := hqyz ▸ (hqe ▸ by simp)
          rcases (show x = y ∨ x = z by simpa using hxz) with rfl | rfl
          · exact hxY hy
          · exact (mem_sdiff.mp hzW).2 (mem_insert_self _ _)
      have hW_sub_Np : W.erase x0 ⊆ Np := fun w hw => mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hW_all hw))).1
      have hT_sub : T.erase x0 ⊆ (univ : B) \ insert x0 Np := fun v hv => by
        obtain ⟨hvx0, hvT⟩ := mem_erase.mp hv
        refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_insert.mp h with rfl | hvNp
        · exact hvx0 rfl
        · exact lin_disj_pair_triple hL hM (T := ⟨T, hTM⟩) hvx0.symm hx0in hvT (mem_nb.mp hvNp)
      have hx0_not_Np : x0 ∉ Np := fun h => not_self_nb x0 h
      have hcomp2 : ((univ : B) \ insert x0 Np).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hx0_not_Np, hNp9]
      have hTer_ge2 : 2 ≤ (T.erase x0).card := by
        rw [card_erase_of_mem hx0in]; have := (mem_filter.mp hTM).2; omega
      have hTeq : T.erase x0 = (univ : B) \ insert x0 Np := eq_of_subset_of_card_le hT_sub (by omega)
      have hx_in_T : x ∈ T := (mem_erase.mp (hTeq ▸ mem_sdiff.mpr ⟨mem_univ _, by simp [hxx0, hx_not_Np]⟩)).2
      have hrem1 : ((T.erase x0).erase x).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxx0, hx_in_T⟩), hTeq, hcomp2]
      obtain ⟨y1, hy1eq⟩ := card_eq_one.mp hrem1
      have hy1_mem : y1 ∈ (T.erase x0).erase x := hy1eq ▸ mem_singleton_self y1
      have hy1x : y1 ≠ x := (mem_erase.mp hy1_mem).1
      have hy1x0 : y1 ≠ x0 := (mem_erase.mp (mem_erase.mp hy1_mem).2).1
      have hy1T : y1 ∈ T := (mem_erase.mp (mem_erase.mp hy1_mem).2).2
      have hy1_not_Np : y1 ∉ Np := fun h =>
        (mem_sdiff.mp (hTeq ▸ (mem_erase.mp hy1_mem).2)).2 (mem_insert_of_mem h)
      have hy1Y : y1 ∈ Y := by
        by_contra hnotY
        have hy1W : y1 ∈ W.erase x0 := mem_erase.mpr ⟨hy1x0, mem_sdiff.mpr ⟨mem_univ _, by simp [hy1x, hnotY]⟩⟩
        exact hy1_not_Np (hW_sub_Np hy1W)
      exact lin_disj_pair_triple hL hM (T := ⟨T, hTM⟩) hy1x.symm hx_in_T hy1T (mem_sdiff.mp (mem_nb.mp hy1Y)).1
    obtain ⟨B₁, hxB₁, hB₁c⟩ := mem_tc.mp hc1tc
    have hB₁_mem : B₁ ∈ cblk c c1 := mem_filter.mpr ⟨mem_attach _ _, hB₁c⟩
    have hc1_er1 : ((cblk c c1).erase B₁).card = 1 := by
      change (cblk c c1).card = 2 at hc1_2; rw [card_erase_of_mem hB₁_mem, hc1_2]
    obtain ⟨B₂, hB₂eq⟩ := card_eq_one.mp hc1_er1
    have hB₂_mem : B₂ ∈ cblk c c1 := (mem_erase.mp (hB₂eq ▸ mem_singleton_self B₂)).2
    have hB₁₂_ne : B₂ ≠ B₁ := (mem_erase.mp (hB₂eq ▸ mem_singleton_self B₂)).1
    have hB₂c : c B₂ = c1 := (mem_filter.mp hB₂_mem).2
    have hB₁_sub : B₁.1.erase x ⊆ W.erase x0 := fun w hw => by
      obtain ⟨hwx, hwB⟩ := mem_erase.mp hw
      have hwY : w ∉ Y := fun h => lin_disj_pair_triple hL hM hwx.symm hxB₁ hwB (mem_sdiff.mp (mem_nb.mp h)).1
      have hwx0 : w ≠ x0 := fun e => by
        have : 0 < td M x0 := card_pos.mpr ⟨B₁.1, mem_filter.mpr ⟨B₁.2, e ▸ hwB⟩⟩; omega
      exact mem_erase.mpr ⟨hwx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩⟩
    have hB₁_ge2 : 2 ≤ (B₁.1.erase x).card := by
      rw [card_erase_of_mem hxB₁]; have := (mem_filter.mp B₁.2).2; omega
    have hB₂_disj : Disjoint B₂.1 B₁.1 := disjoint_left.mpr fun v hv2 hv1 =>
      hc B₂ B₁ hB₁₂_ne ⟨v, mem_inter.mpr ⟨hv2, hv1⟩⟩ (hB₂c.trans hB₁c.symm)
    have hB₂_sub : B₂.1 ⊆ (B₂.1 ∩ Y) ∪ ((W.erase x0) \ B₁.1.erase x) := fun v hv => by
      by_cases hvY : v ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx : v ≠ x := fun e => disjoint_left.mp hB₂_disj hv (e ▸ hxB₁)
        have hvx0 : v ≠ x0 := fun e => by
          have : 0 < td M x0 := card_pos.mpr ⟨B₂.1, mem_filter.mpr ⟨B₂.2, e ▸ hv⟩⟩; omega
        have hvW : v ∈ W.erase x0 := mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩
        exact mem_union_right _ (mem_sdiff.mpr ⟨hvW, fun h => disjoint_left.mp hB₂_disj hv (mem_erase.mp h).2⟩)
    have hB₂Y_ge2 : 2 ≤ (B₂.1 ∩ Y).card := by
      have h3 : 3 ≤ B₂.1.card := (mem_filter.mp B₂.2).2
      have hle := (card_le_card hB₂_sub).trans (card_union_le _ _)
      rw [card_sdiff_of_subset hB₁_sub, hW_er3] at hle; omega
    have hB₀₂_ne : B₀ ≠ B₂ := fun e => hc01 (hB₀_c.symm.trans ((congrArg c e).trans hB₂c))
    have hmass2 := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 {B₀, B₂} (by
      intro b hb; rcases (show b = B₀ ∨ b = B₂ by simpa using hb) with rfl | rfl
      · exact hB₀_c.symm ▸ hc0U
      · exact hB₂c.symm ▸ hc1U)
    rw [sum_pair hB₀₂_ne] at hmass2
    change PY.card + ((B₀.1 ∩ Y).card.choose 2 + (B₂.1 ∩ Y).card.choose 2) + 35 ≤ 2 * P.card + 3 * R.card at hmass2
    have hB₂_ch : 1 ≤ (B₂.1 ∩ Y).card.choose 2 := by
      have := Nat.choose_le_choose 2 hB₂Y_ge2; exact (show 1 = Nat.choose 2 2 by decide) ▸ this
    have hPY0 : PY.card = 0 := by omega
    have hB₀Y_le1 : (B₀.1 ∩ Y).card ≤ 1 := by
      by_contra! hge2
      have := Nat.choose_le_choose 2 hge2
      rw [show Nat.choose 2 2 = 1 by decide] at this; omega
    omega

private lemma no_rdeg7_ne_Z3_with_x0 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    (hbal : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) (hux2 : (used c A x).card = 2)
    (hPle6 : (A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).card ≤ 6)
    (htc2 : ∀ i ∈ tc c x, 2 ≤ csz c i)
    (hx0Y : x0 ∉ nb (remaining M A) x)
    (hx0Z : x0 ∈ (A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x)
    (hZ3 : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x).card = 3) :
    False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let U := used c A x
  let R := (Triples M).attach.filter fun b => c b ∈ F
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z := P.biUnion fun p => p.1 \ Y
  have hF4 : F.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux2]
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  change x0 ∉ Y at hx0Y
  change x0 ∈ Z at hx0Z
  change Z.card = 3 at hZ3
  have hx0W : x0 ∈ W := hZW hx0Z
  have hxZ : x ∉ Z := fun h => (mem_sdiff.mp (hZW h)).2 (mem_insert_self _ _)
  have hZ_er2 : (Z.erase x0).card = 2 := by rw [card_erase_of_mem hx0Z, hZ3]
  obtain ⟨z1, z2, hz12, hZerEq⟩ := card_eq_two.mp hZ_er2
  have hz1Z : z1 ∈ Z := (mem_erase.mp (hZerEq ▸ mem_insert_self z1 {z2})).2
  have hz2Z : z2 ∈ Z := (mem_erase.mp (hZerEq ▸ mem_insert_of_mem (mem_singleton_self z2))).2
  have hz1x0 : z1 ≠ x0 := (mem_erase.mp (hZerEq ▸ mem_insert_self z1 {z2})).1
  have hz2x0 : z2 ≠ x0 := (mem_erase.mp (hZerEq ▸ mem_insert_of_mem (mem_singleton_self z2))).1
  have hZeq : Z = {x0, z1, z2} := by
    ext v; constructor
    · intro hv; by_cases h : v = x0
      · simp [h]
      · have hv' : v ∈ Z.erase x0 := mem_erase.mpr ⟨h, hv⟩
        rw [hZerEq] at hv'; rcases (show v = z1 ∨ v = z2 by simpa using hv') with rfl | rfl <;> simp
    · intro hv; rcases (show v = x0 ∨ v = z1 ∨ v = z2 by simpa using hv) with rfl | rfl | rfl <;> assumption
  let pz (z : V) := P.filter fun p => z ∈ p.1
  have hz_info (z : V) (hz : z ∈ Z) :
      1 ≤ (pz z).card ∧ (pz z).card ≤ ac A z ∧ 6 ≤ rdeg M A z ∧
      (z ≠ x0 → (pz z).card ≤ 2 ∧ (used c A z).card ≤ 3) ∧
      (z = x0 → (pz z).card ≤ 3) := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, _, he, hrw⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hpos1 : 1 ≤ (pz z).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have hsub : pz z ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    have hle : (pz z).card ≤ ac A z := card_le_card hsub
    have hsp := residual_split hA z
    refine ⟨hpos1, hle, hrw, fun hzx0 => ?_, fun hzx0 => ?_⟩
    · have := huniq z hzx0; have := rdeg_add_used_le_of_pd hM hc hA this (by omega); omega
    · subst hzx0; omega
  have hpz_sum : P.card = (pz x0).card + (pz z1).card + (pz z2).card := by
    have hun : P = Z.biUnion pz := by
      ext p; simp only [mem_biUnion, pz, mem_filter]
      exact ⟨fun hp => by
        obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
        have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
        exact ⟨z, mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩, hp, by simp [he]⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    conv_lhs => rw [hun]
    rw [card_biUnion (fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro p hpa hpb
      obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hpa).1
      have haY : a ∉ Y := fun h => (mem_sdiff.mp (hZW ha)).2 (mem_insert_of_mem h)
      have hbY : b ∉ Y := fun h => (mem_sdiff.mp (hZW hb)).2 (mem_insert_of_mem h)
      have hae : a ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpa).2
      have hbe : b ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpb).2
      have haz : a = z := (show a = y ∨ a = z by simpa using hae).resolve_left (fun e => haY (e ▸ hy))
      have hbz : b = z := (show b = y ∨ b = z by simpa using hbe).resolve_left (fun e => hbY (e ▸ hy))
      exact hab (haz.trans hbz.symm))]
    rw [hZeq, sum_insert (by simp [hz1x0.symm, hz2x0.symm]), sum_insert (by simp [hz12]), sum_singleton]; omega
  have htdx1 : 1 ≤ td M x := by
    have hsp := residual_split hA x; have huc := used_card hc hA x; have hpd := huniq x hxx0; omega
  have hsumU3 : 3 ≤ ∑ i ∈ U, csz c i := by
    obtain ⟨i0, hi0⟩ := card_pos.mp (show 0 < (tc c x).card by rw [tc_card hc]; omega)
    have hi0U : i0 ∈ U := mem_union_left _ hi0
    have h2 : 2 ≤ csz c i0 := htc2 i0 hi0
    rw [← add_sum_erase U (csz c) hi0U]
    have h1 : 1 ≤ ∑ i ∈ U.erase i0, csz c i := by
      calc 1 = ∑ _i ∈ U.erase i0, 1 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi0U, hux2, mul_one]
        _ ≤ ∑ i ∈ U.erase i0, csz c i := sum_le_sum fun i _ => hpos i
    omega
  have hm_eq : R.card + ∑ i ∈ U, csz c i = (Triples M).card := by
    have hReq : R.card = ∑ j ∈ F, csz c j := by
      have heq : R = F.biUnion (cblk c) := by ext b; simp [R, cblk]
      rw [heq, card_biUnion (fun a _ b _ hab => by
        change Disjoint (cblk c a) (cblk c b)
        rw [disjoint_left]; intro T hTa hTb
        exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    have hsp := sum_sdiff (subset_univ F) (f := csz c)
    have hcomp : (univ : Finset I) \ F = U := by ext j; simp [F, U]
    rw [hcomp] at hsp
    have htot := sum_csz_eq c
    change (∑ j ∈ U, csz c j) + ∑ j ∈ F, csz c j = ∑ j : I, csz c j at hsp
    omega
  have hmass0 := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 ∅ (by simp)
  simp only [sum_empty, add_zero] at hmass0
  change ((Pairs M).filter fun e => e ⊆ Y).card + 35 ≤ 2 * P.card + 3 * R.card at hmass0
  have hm_ge11 : 11 ≤ (Triples M).card := by change P.card ≤ 6 at hPle6; omega
  have hm_eq11 : (Triples M).card = 11 := by
    by_contra hne11
    have hm12 : 12 ≤ (Triples M).card := by omega
    let Ssub := insert x Z
    have hsum_Ssub : 7 + ac A x + 9 + (6 + ac A z1) + (6 + ac A z2) ≤ ∑ v ∈ Ssub, pd M v := by
      rw [sum_insert hxZ, hZeq, sum_insert (by simp [hz1x0.symm, hz2x0.symm]),
        sum_insert (by simp [hz12]), sum_singleton]
      have hspx := residual_split hA x; have hsp1 := residual_split hA z1; have hsp2 := residual_split hA z2
      have hr1 := (hz_info z1 hz1Z).2.2.1; have hr2 := (hz_info z2 hz2Z).2.2.1
      omega
    have hP_Ssub : ((Pairs M).filter fun e => e ⊆ Ssub).card + (pz z1).card + (pz z2).card ≤
        ac A x + 2 + ac A z1 + ac A z2 := by
      let P1 := ((Pairs M).filter fun e => e ⊆ Ssub).filter fun e => x ∈ e
      let P2 := ((Pairs M).filter fun e => e ⊆ Ssub).filter fun e => x ∉ e
      have hsp := card_filter_add_card_filter_not (s := (Pairs M).filter fun e => e ⊆ Ssub) (p := fun e => x ∈ e)
      have hP1 : P1.card ≤ ac A x := by
        have hsub : P1 ⊆ (ai A x).image Prod.fst := fun e he => by
          obtain ⟨heP, hxe⟩ := mem_filter.mp he; obtain ⟨hePairs, heS⟩ := mem_filter.mp heP
          by_cases heE : e ∈ E
          · obtain ⟨w, hwx, hew⟩ := ends (pair2 hePairs) hxe
            have hwY : w ∈ Y := mem_nb.mpr (hew ▸ heE)
            have hwZ : w ∈ Z := (mem_insert.mp (heS (by simp [hew]))).resolve_left hwx
            exact ((mem_sdiff.mp (hZW hwZ)).2 (mem_insert_of_mem hwY)).elim
          · have heA : e ∈ A.image Prod.fst := by by_contra h; exact heE (mem_sdiff.mpr ⟨hePairs, h⟩)
            obtain ⟨p, hpA, rfl⟩ := mem_image.mp heA
            exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hpA, hxe⟩, rfl⟩
        exact (card_le_card hsub).trans card_image_le
      have hP2_sub : P2 ⊆ Z.powersetCard 2 := fun e he => by
        obtain ⟨heP, hxne⟩ := mem_filter.mp he; obtain ⟨hePairs, heS⟩ := mem_filter.mp heP
        refine mem_powersetCard.mpr ⟨fun v hv => (mem_insert.mp (heS hv)).resolve_left (fun h => hxne (h ▸ hv)), pair2 hePairs⟩
      have hP2_le3 : P2.card ≤ 3 := (card_le_card hP2_sub).trans (by rw [card_powersetCard, hZ3]; decide)
      have h1_le := (hz_info z1 hz1Z).2.1; have h2_le := (hz_info z2 hz2Z).2.1
      by_cases hP2_3 : P2.card = 3
      · have hP2_eq : P2 = Z.powersetCard 2 := eq_of_subset_of_card_le hP2_sub (by rw [card_powersetCard, hZ3, show Nat.choose 3 2 = 3 by decide]; omega)
        have hm01 : ({x0, z1} : B) ∈ Pairs M := (mem_filter.mp (mem_filter.mp (hP2_eq ▸ mem_powersetCard.mpr ⟨by intro v hv; rcases (show v = x0 ∨ v = z1 by simpa using hv) with rfl | rfl <;> assumption, card_pair hz1x0.symm⟩)).1).1
        have hm02 : ({x0, z2} : B) ∈ Pairs M := (mem_filter.mp (mem_filter.mp (hP2_eq ▸ mem_powersetCard.mpr ⟨by intro v hv; rcases (show v = x0 ∨ v = z2 by simpa using hv) with rfl | rfl <;> assumption, card_pair hz2x0.symm⟩)).1).1
        have hm12 : ({z1, z2} : B) ∈ Pairs M := (mem_filter.mp (mem_filter.mp (hP2_eq ▸ mem_powersetCard.mpr ⟨by intro v hv; rcases (show v = z1 ∨ v = z2 by simpa using hv) with rfl | rfl <;> assumption, card_pair hz12⟩)).1).1
        have hnot_all : ¬ (({x0, z1} : B) ∈ E ∧ ({x0, z2} : B) ∈ E ∧ ({z1, z2} : B) ∈ E) :=
          fun ⟨h1, h2, h3⟩ => s6_triangle_free hM hx0_pd huniq hc hA hmin
            (hz_info x0 hx0Z).2.2.1 (hz_info z1 hz1Z).2.2.1 (hz_info z2 hz2Z).2.2.1 h1 h2 h3
        have hstrict (z : V) (e : B) (hePairs : e ∈ Pairs M) (heNotE : e ∉ E) (heZ : e ⊆ Z) (hze : z ∈ e) :
            (pz z).card + 1 ≤ ac A z := by
          have heA : e ∈ A.image Prod.fst := by by_contra h; exact heNotE (mem_sdiff.mpr ⟨hePairs, h⟩)
          obtain ⟨q, hqA, hqe⟩ := mem_image.mp heA
          have hq_ai : q ∈ ai A z := mem_filter.mpr ⟨hqA, hqe ▸ hze⟩
          have hq_not_pz : q ∉ pz z := fun hq => by
            obtain ⟨y, hy⟩ := (mem_filter.mp (mem_filter.mp hq).1).2.2
            have hyZ : y ∈ Z := heZ (hqe ▸ (mem_inter.mp hy).1)
            exact (mem_sdiff.mp (hZW hyZ)).2 (mem_insert_of_mem (mem_inter.mp hy).2)
          have hsub : insert q (pz z) ⊆ ai A z := insert_subset hq_ai fun r hr =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hq_not_pz] at hle; exact hle
        by_cases h1 : ({x0, z1} : B) ∈ E
        · by_cases h2 : ({x0, z2} : B) ∈ E
          · have h3 : ({z1, z2} : B) ∉ E := fun h => hnot_all ⟨h1, h2, h⟩
            have := hstrict z1 {z1, z2} hm12 h3 (by intro v hv; rcases (show v = z1 ∨ v = z2 by simpa using hv) with rfl | rfl <;> assumption) (by simp)
            change P1.card + P2.card = _ at hsp; omega
          · have := hstrict z2 {x0, z2} hm02 h2 (by intro v hv; rcases (show v = x0 ∨ v = z2 by simpa using hv) with rfl | rfl <;> assumption) (by simp)
            change P1.card + P2.card = _ at hsp; omega
        · have := hstrict z1 {x0, z1} hm01 h1 (by intro v hv; rcases (show v = x0 ∨ v = z1 by simpa using hv) with rfl | rfl <;> assumption) (by simp)
          change P1.card + P2.card = _ at hsp; omega
      · change P1.card + P2.card = _ at hsp; omega
    have hP_Ssub_le : ((Pairs M).filter fun e => e ⊆ Ssub).card ≤
        ac A x + 2 + ac A z1 + ac A z2 - (pz z1).card - (pz z2).card := by omega
    have hid := sum_pd_subset_le M Ssub hP_Ssub_le
    have hspd := sum_pd_le hL hM
    have h1_le := (hz_info z1 hz1Z).2.1; have h2_le := (hz_info z2 hz2Z).2.1
    have hpz1 := (hz_info z1 hz1Z).1; have hpz2 := (hz_info z2 hz2Z).1
    omega
  have hP6 : P.card = 6 := by change P.card ≤ 6 at hPle6; omega
  have hR8 : R.card = 8 := by omega
  have hsumU_eq3 : ∑ i ∈ U, csz c i = 3 := by omega
  obtain ⟨c1, hc1tc⟩ := card_pos.mp (show 0 < (tc c x).card by rw [tc_card hc]; omega)
  have hc1U : c1 ∈ U := mem_union_left _ hc1tc
  have hc1_ge2 : 2 ≤ csz c c1 := htc2 c1 hc1tc
  have hUer1 : (U.erase c1).card = 1 := by rw [card_erase_of_mem hc1U, hux2]
  obtain ⟨c0, hUer_eq⟩ := card_eq_one.mp hUer1
  have hc0U : c0 ∈ U := (mem_erase.mp (hUer_eq ▸ mem_singleton_self c0)).2
  have hc01 : c0 ≠ c1 := (mem_erase.mp (hUer_eq ▸ mem_singleton_self c0)).1
  have hc0_1 : csz c c0 = 1 := by
    have hsp := add_sum_erase U (csz c) hc1U; rw [hUer_eq, sum_singleton] at hsp
    have := hpos c0; omega
  have hc1_2 : csz c c1 = 2 := by
    have hsp := add_sum_erase U (csz c) hc1U; rw [hUer_eq, sum_singleton] at hsp; omega
  have hc0_not_tc : c0 ∉ tc c x := fun h => by have := htc2 c0 h; omega
  have hc0_pc : c0 ∈ pc A x := (mem_union.mp hc0U).resolve_left hc0_not_tc
  obtain ⟨px, hpxA, hxpx, hpxc0⟩ := mem_pc.mp hc0_pc
  obtain ⟨w0, hxw0, hpx_eq⟩ := ends (pair2 (hA.1 px hpxA).1) hxpx
  have hw0Y : w0 ∉ Y := fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨px, hpxA, hpx_eq⟩)
  have hw0W : w0 ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hxw0, hw0Y]⟩
  obtain ⟨B₀, hB₀_eq⟩ := card_eq_one.mp hc0_1
  have hB₀_mem : B₀ ∈ cblk c c0 := hB₀_eq ▸ mem_singleton_self B₀
  have hB₀_c : c B₀ = c0 := (mem_filter.mp hB₀_mem).2
  have hcov_c0 : cover c c0 = B₀.1 := by ext v; simp [cover, hB₀_eq]
  have hxB₀ : x ∉ B₀.1 := fun h => disjoint_left.mp ((hA.1 px hpxA).2 B₀ (hB₀_c.trans hpxc0.symm)) h hxpx
  have hw0B₀ : w0 ∉ B₀.1 := fun h =>
    disjoint_left.mp ((hA.1 px hpxA).2 B₀ (hB₀_c.trans hpxc0.symm)) h (by simp [hpx_eq])
  have hex_j3 : ∃ j3 ∈ F, csz c j3 = 3 := by
    by_contra! hle2
    have h21 := pair_cov_le_21 hL hM hY7 (c := c) (F := F) (fun j hj => by have := hcsz3 j; have := hle2 j hj; omega) hF4
    have htotY : (∑ j ∈ F, (Y \ cover c j).card) + (∑ j ∈ F, (Y ∩ cover c j).card) = 28 := by
      rw [← sum_add_distrib]
      calc ∑ j ∈ F, ((Y \ cover c j).card + (Y ∩ cover c j).card)
          = ∑ _j ∈ F, 7 := sum_congr rfl fun j _ => by rw [card_sdiff_add_card_inter, hY7]
        _ = 28 := by rw [sum_const, smul_eq_mul, hF4]
    have hPge := P_ge_sum_sdiff_cover hA hmin (F := F) Subset.rfl (by
      intro p hp
      obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
      refine ⟨y, ⟨hy, by simp [he]⟩, fun w ⟨hwY, hwp⟩ => ?_⟩
      rw [he] at hwp; exact (show w = y ∨ w = z by simpa using hwp).resolve_right (fun e => hzY' (e ▸ hwY)))
    change ∑ j ∈ F, (Y \ cover c j).card ≤ P.card at hPge
    omega
  have hx0_not_B₀ : x0 ∉ B₀.1 := by
    intro hx0B₀
    have htd1 : 1 ≤ td M x0 := card_pos.mpr ⟨B₀.1, mem_filter.mpr ⟨B₀.2, hx0B₀⟩⟩
    have hqd0 : (M.filter fun b => b.card = 4 ∧ x0 ∈ b).card = 0 := by have := d_bound_quad hM x0; omega
    have hB₀3 : B₀.1.card = 3 := by
      have h3 := (mem_filter.mp B₀.2).2
      have h4 := QuadFrame.maxSize hL B₀.1 (QuadCore.subset hM (mem_filter.mp B₀.2).1)
      by_contra hne3
      have : 0 < (M.filter fun b => b.card = 4 ∧ x0 ∈ b).card :=
        card_pos.mpr ⟨B₀.1, mem_filter.mpr ⟨(mem_filter.mp B₀.2).1, by omega, hx0B₀⟩⟩
      omega
    obtain ⟨j3, hj3F, hj3_3⟩ := hex_j3
    have hj3_not : j3 ∉ tc c x0 := fun h => by
      have htd2 : 2 ≤ td M x0 := by
        rw [← tc_card hc]
        have hne : c0 ≠ j3 := fun e => (mem_sdiff.mp hj3F).2 (e ▸ hc0U)
        rw [← card_pair hne]
        exact card_le_card fun k hk => by
          rcases (show k = c0 ∨ k = j3 by simpa using hk) with rfl | hk2
          · exact mem_tc.mpr ⟨B₀, hx0B₀, hB₀_c⟩
          · rw [hk2]; exact h
      have := d_bound hM x0; omega
    have := pigeonhole_triple_not_size3 hc hbal hx0B₀ hB₀3 (hB₀_c.symm ▸ hc0_1) hj3_not
    omega
  let PY := (Pairs M).filter fun e => e ⊆ Y
  have hmass_B₀ := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 {B₀} (by
    intro b hb; rw [mem_singleton.mp hb, hB₀_c]; exact hc0U)
  rw [sum_singleton] at hmass_B₀
  change PY.card + (B₀.1 ∩ Y).card.choose 2 + 35 ≤ 2 * P.card + 3 * R.card at hmass_B₀
  have hB₀Y_le2 : (B₀.1 ∩ Y).card ≤ 2 := by
    by_contra! hge3
    have := Nat.choose_le_choose 2 hge3; rw [show Nat.choose 3 2 = 3 by decide] at this; omega
  have hpz0_le3 := (hz_info x0 hx0Z).2.2.2.2 rfl
  have hpz1_le2 := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.1
  have hpz2_le2 := (hz_info z2 hz2Z).2.2.2.1 hz2x0 |>.1
  by_cases hpz0_3 : (pz x0).card = 3
  ·
    have hr0_ge6 := (hz_info x0 hx0Z).2.2.1
    have hle_ac0 := (hz_info x0 hx0Z).2.1
    have hspx0 := residual_split hA x0
    have hac0_3 : ac A x0 = 3 := by omega
    have hr0_6 : rdeg M A x0 = 6 := by omega
    have hpz0_eq : pz x0 = ai A x0 := eq_of_subset_of_card_le
      (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
      (by change ac A x0 ≤ (pz x0).card; omega)
    have hc0_not_used0 : c0 ∉ used c A x0 := by
      intro hu; rcases mem_union.mp hu with ht | hp
      · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
        have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
          T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
        exact hx0_not_B₀ (hTB ▸ hx0T)
      · obtain ⟨q, hqA, hx0q, hqc0⟩ := mem_pc.mp hp
        have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩
        rw [← hpz0_eq] at hq_ai
        have hqP : q ∈ P := (mem_filter.mp hq_ai).1
        exact (mem_sdiff.mp (mem_filter.mp hqP).2.1).2 (hqc0 ▸ hc0U)
    have hw0x0 : w0 ≠ x0 := fun e => hc0_not_used0 (mem_union_right _ (mem_pc.mpr ⟨px, hpxA, e ▸ by simp [hpx_eq], hpxc0⟩))
    let W2 := (W.erase x0).erase w0
    have hW2_card : W2.card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hw0x0, hw0W⟩), card_erase_of_mem hx0W, hW4]
    let Bok := W2 \ B₀.1
    have hB₀_sub : B₀.1 ⊆ (B₀.1 ∩ Y) ∪ (B₀.1 ∩ W2) := fun v hv => by
      by_cases hvY : v ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx : v ≠ x := fun e => hxB₀ (e ▸ hv)
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
        have hvx0 : v ≠ x0 := fun e => hx0_not_B₀ (e ▸ hv)
        have hvw0 : v ≠ w0 := fun e => hw0B₀ (e ▸ hv)
        exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvx0, hvW⟩⟩⟩)
    have hB₀_ge3 : 3 ≤ (B₀.1 ∩ Y).card + (B₀.1 ∩ W2).card := by
      have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2
      have hle := (card_le_card hB₀_sub).trans (card_union_le _ _); omega
    have hBok_card : Bok.card + (B₀.1 ∩ W2).card = 2 := by
      have h := card_sdiff_add_card_inter W2 B₀.1; rw [inter_comm] at h; rw [hW2_card] at h; exact h
    have hS₂_bound : (nb E x0 ∩ Y).card ≤ (B₀.1 ∩ Y).card + 2 * PY.card + Bok.card := by
      have h := color_cover_Y_bound hA c0 Y (nb E x0 ∩ Y) Bok inter_subset_right
        (fun y hy => (mem_union.mp ((no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)) ▸ mem_univ c0)).resolve_left hc0_not_used0)
        (fun p hpA hpc0 y hyp hyY v hvp _ hvY => by
          have hvx : v ≠ x := fun e => by
            have hpeq : p = px := by
              by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) hxpx
            rw [hpeq, hpx_eq] at hyp
            rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl
            · exact hxY hyY
            · exact hw0Y hyY
          have hvw0 : v ≠ w0 := fun e => by
            have hpeq : p = px := by
              by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) (by simp [hpx_eq])
            rw [hpeq, hpx_eq] at hyp
            rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl
            · exact hxY hyY
            · exact hw0Y hyY
          have hvx0 : v ≠ x0 := fun e => hc0_not_used0 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp, hpc0⟩))
          have hvB₀ : v ∉ B₀.1 := fun h => disjoint_left.mp ((hA.1 p hpA).2 B₀ (hB₀_c.trans hpc0.symm)) h hvp
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩, hvB₀⟩)
      rw [hcov_c0, inter_comm Y B₀.1] at h; exact h
    have hW_er3 : (W.erase x0).card = 3 := by rw [card_erase_of_mem hx0W, hW4]
    have hdeg0_split : 6 ≤ (nb E x0 ∩ Y).card + (nb E x0 ∩ W.erase x0).card := by
      have hsub : nb E x0 ⊆ (nb E x0 ∩ Y) ∪ (nb E x0 ∩ W.erase x0) := fun v hv => by
        by_cases hvY : v ∈ Y
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
        · have hvx : v ≠ x := fun e => by
            subst e; have h := mem_nb.mp hv; rw [pair_comm] at h; exact hx0Y (mem_nb.mpr h)
          have hvx0 : v ≠ x0 := fun e => not_self_nb x0 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hv))).1)
          exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [nb_card hrem2] at hle; change rdeg M A x0 ≤ _ at hle; omega
    by_cases hY4 : 4 ≤ (nb E x0 ∩ Y).card
    · set kY := (B₀.1 ∩ Y).card
      interval_cases kY
      · omega
      · omega
      · rw [show Nat.choose 2 2 = 1 by decide] at hmass_B₀; omega
    · have hY3 : (nb E x0 ∩ Y).card = 3 := by
        have : (nb E x0 ∩ W.erase x0).card ≤ 3 := (card_le_card inter_subset_right).trans hW_er3.le
        omega
      have hW_all : W.erase x0 ⊆ nb E x0 := by
        have heq := eq_of_subset_of_card_le (inter_subset_right (s₁ := nb E x0) (s₂ := W.erase x0)) (by omega)
        intro w hw; exact (mem_inter.mp (heq ▸ hw)).1
      have htd0 : td M x0 = 0 := by
        by_contra hne0
        obtain ⟨T, hx0T⟩ := card_pos.mp (show 0 < ((Triples M).filter fun t => x0 ∈ t).card by change 0 < td M x0; omega)
        obtain ⟨hTM, hx0in⟩ := mem_filter.mp hx0T
        let Np := nb (Pairs M) x0
        have hNp9 : Np.card = 9 := by rw [nb_card (fun _ he => pair2 he)]; exact hx0_pd
        have hx_not_Np : x ∉ Np := fun h => by
          have hpx0 : ({x0, x} : B) ∈ Pairs M := mem_nb.mp h
          by_cases hE : ({x0, x} : B) ∈ E
          · rw [pair_comm] at hE; exact hx0Y (mem_nb.mpr hE)
          · have hA_in : ({x0, x} : B) ∈ A.image Prod.fst := by by_contra hnot; exact hE (mem_sdiff.mpr ⟨hpx0, hnot⟩)
            obtain ⟨q, hqA, hqe⟩ := mem_image.mp hA_in
            have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, by simp [hqe]⟩
            rw [← hpz0_eq] at hq_ai
            have hqP : q ∈ P := (mem_filter.mp hq_ai).1
            obtain ⟨y, hy, z, hzW, hqyz, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hqP
            have hxz : x ∈ ({y, z} : B) := hqyz ▸ (hqe ▸ by simp)
            rcases (show x = y ∨ x = z by simpa using hxz) with rfl | rfl
            · exact hxY hy
            · exact (mem_sdiff.mp hzW).2 (mem_insert_self _ _)
        have hW_sub_Np : W.erase x0 ⊆ Np := fun w hw => mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (hW_all hw))).1
        have hT_sub : T.erase x0 ⊆ (univ : B) \ insert x0 Np := fun v hv => by
          obtain ⟨hvx0, hvT⟩ := mem_erase.mp hv
          refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
          rcases mem_insert.mp h with rfl | hvNp
          · exact hvx0 rfl
          · exact lin_disj_pair_triple hL hM (T := ⟨T, hTM⟩) hvx0.symm hx0in hvT (mem_nb.mp hvNp)
        have hcomp2 : ((univ : B) \ insert x0 Np).card = 2 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem (fun h => not_self_nb x0 h), hNp9]
        have hTer_ge2 : 2 ≤ (T.erase x0).card := by rw [card_erase_of_mem hx0in]; have := (mem_filter.mp hTM).2; omega
        have hTeq : T.erase x0 = (univ : B) \ insert x0 Np := eq_of_subset_of_card_le hT_sub (by omega)
        have hx_in_T : x ∈ T := (mem_erase.mp (hTeq ▸ mem_sdiff.mpr ⟨mem_univ _, by simp [hxx0, hx_not_Np]⟩)).2
        have hrem1 : ((T.erase x0).erase x).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxx0, hx_in_T⟩), hTeq, hcomp2]
        obtain ⟨y1, hy1eq⟩ := card_eq_one.mp hrem1
        have hy1_mem : y1 ∈ (T.erase x0).erase x := hy1eq ▸ mem_singleton_self y1
        have hy1x : y1 ≠ x := (mem_erase.mp hy1_mem).1
        have hy1x0 : y1 ≠ x0 := (mem_erase.mp (mem_erase.mp hy1_mem).2).1
        have hy1T : y1 ∈ T := (mem_erase.mp (mem_erase.mp hy1_mem).2).2
        have hy1_not_Np : y1 ∉ Np := fun h => (mem_sdiff.mp (hTeq ▸ (mem_erase.mp hy1_mem).2)).2 (mem_insert_of_mem h)
        have hy1Y : y1 ∈ Y := by
          by_contra hnotY
          exact hy1_not_Np (hW_sub_Np (mem_erase.mpr ⟨hy1x0, mem_sdiff.mpr ⟨mem_univ _, by simp [hy1x, hnotY]⟩⟩))
        exact lin_disj_pair_triple hL hM (T := ⟨T, hTM⟩) hy1x.symm hx_in_T hy1T (mem_sdiff.mp (mem_nb.mp hy1Y)).1
      obtain ⟨B₁, hxB₁, hB₁c⟩ := mem_tc.mp hc1tc
      have hB₁_mem : B₁ ∈ cblk c c1 := mem_filter.mpr ⟨mem_attach _ _, hB₁c⟩
      have hc1_er1 : ((cblk c c1).erase B₁).card = 1 := by
        change (cblk c c1).card = 2 at hc1_2; rw [card_erase_of_mem hB₁_mem, hc1_2]
      obtain ⟨B₂, hB₂eq⟩ := card_eq_one.mp hc1_er1
      have hB₂_mem : B₂ ∈ cblk c c1 := (mem_erase.mp (hB₂eq ▸ mem_singleton_self B₂)).2
      have hB₁₂_ne : B₂ ≠ B₁ := (mem_erase.mp (hB₂eq ▸ mem_singleton_self B₂)).1
      have hB₂c : c B₂ = c1 := (mem_filter.mp hB₂_mem).2
      have hB₁_sub : B₁.1.erase x ⊆ W.erase x0 := fun w hw => by
        obtain ⟨hwx, hwB⟩ := mem_erase.mp hw
        have hwY : w ∉ Y := fun h => lin_disj_pair_triple hL hM hwx.symm hxB₁ hwB (mem_sdiff.mp (mem_nb.mp h)).1
        have hwx0 : w ≠ x0 := fun e => by have : 0 < td M x0 := card_pos.mpr ⟨B₁.1, mem_filter.mpr ⟨B₁.2, e ▸ hwB⟩⟩; omega
        exact mem_erase.mpr ⟨hwx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩⟩
      have hB₁_ge2 : 2 ≤ (B₁.1.erase x).card := by rw [card_erase_of_mem hxB₁]; have := (mem_filter.mp B₁.2).2; omega
      have hB₂_disj : Disjoint B₂.1 B₁.1 := disjoint_left.mpr fun v hv2 hv1 =>
        hc B₂ B₁ hB₁₂_ne ⟨v, mem_inter.mpr ⟨hv2, hv1⟩⟩ (hB₂c.trans hB₁c.symm)
      have hB₂_sub : B₂.1 ⊆ (B₂.1 ∩ Y) ∪ ((W.erase x0) \ B₁.1.erase x) := fun v hv => by
        by_cases hvY : v ∈ Y
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
        · have hvx : v ≠ x := fun e => disjoint_left.mp hB₂_disj hv (e ▸ hxB₁)
          have hvx0 : v ≠ x0 := fun e => by have : 0 < td M x0 := card_pos.mpr ⟨B₂.1, mem_filter.mpr ⟨B₂.2, e ▸ hv⟩⟩; omega
          exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩,
            fun h => disjoint_left.mp hB₂_disj hv (mem_erase.mp h).2⟩)
      have hB₂Y_ge2 : 2 ≤ (B₂.1 ∩ Y).card := by
        have h3 : 3 ≤ B₂.1.card := (mem_filter.mp B₂.2).2
        have hle := (card_le_card hB₂_sub).trans (card_union_le _ _)
        rw [card_sdiff_of_subset hB₁_sub, hW_er3] at hle; omega
      have hB₀₂_ne : B₀ ≠ B₂ := fun e => hc01 (hB₀_c.symm.trans ((congrArg c e).trans hB₂c))
      have hmass2 := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 {B₀, B₂} (by
        intro b hb; rcases (show b = B₀ ∨ b = B₂ by simpa using hb) with rfl | rfl
        · exact hB₀_c.symm ▸ hc0U
        · exact hB₂c.symm ▸ hc1U)
      rw [sum_pair hB₀₂_ne] at hmass2
      change PY.card + ((B₀.1 ∩ Y).card.choose 2 + (B₂.1 ∩ Y).card.choose 2) + 35 ≤ 2 * P.card + 3 * R.card at hmass2
      have hB₂_ch : 1 ≤ (B₂.1 ∩ Y).card.choose 2 := by
        have := Nat.choose_le_choose 2 hB₂Y_ge2; exact (show 1 = Nat.choose 2 2 by decide) ▸ this
      have hPY0 : PY.card = 0 := by omega
      have hB₀Y_le1 : (B₀.1 ∩ Y).card ≤ 1 := by
        by_contra! hge2; have := Nat.choose_le_choose 2 hge2; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
      omega
  ·
    have hpz1_2 : (pz z1).card = 2 := by omega
    have hpz2_2 : (pz z2).card = 2 := by omega
    have hzk_info (z : V) (hz : z = z1 ∨ z = z2) :
        ac A z = 2 ∧ td M z ≤ 1 ∧ c0 ∉ pc A z ∧ z ≠ w0 ∧ 3 ≤ (nb E z ∩ Y).card := by
      have hzZ : z ∈ Z := by rcases hz with rfl | rfl; exact hz1Z; exact hz2Z
      have hzx0 : z ≠ x0 := by rcases hz with rfl | rfl; exact hz1x0; exact hz2x0
      have hpz2' : (pz z).card = 2 := by rcases hz with rfl | rfl; exact hpz1_2; exact hpz2_2
      have hrz := (hz_info z hzZ).2.2.1
      have hle := (hz_info z hzZ).2.1
      have hsp := residual_split hA z
      have hpd := huniq z hzx0
      have hac2 : ac A z = 2 := by omega
      have huz3 := (hz_info z hzZ).2.2.2.1 hzx0 |>.2
      have huc := used_card hc hA z
      have htd1 : td M z ≤ 1 := by omega
      have hpz_eq : pz z = ai A z := eq_of_subset_of_card_le
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
        (by change ac A z ≤ (pz z).card; omega)
      have hc0_not_pc : c0 ∉ pc A z := fun hp => by
        obtain ⟨q, hqA, hzq, hqc0⟩ := mem_pc.mp hp
        have hq_ai : q ∈ ai A z := mem_filter.mpr ⟨hqA, hzq⟩
        rw [← hpz_eq] at hq_ai
        have hqP : q ∈ P := (mem_filter.mp hq_ai).1
        exact (mem_sdiff.mp (mem_filter.mp hqP).2.1).2 (hqc0 ▸ hc0U)
      have hzw0 : z ≠ w0 := fun e => hc0_not_pc (mem_pc.mpr ⟨px, hpxA, e ▸ by simp [hpx_eq], hpxc0⟩)
      have hdegY3 : 3 ≤ (nb E z ∩ Y).card := by
        have hsub : nb E z ⊆ (nb E z ∩ Y) ∪ (W.erase z) := fun v hv => by
          by_cases hvY : v ∈ Y
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
          · have hvx : v ≠ x := fun e => by
              subst e; have h := mem_nb.mp hv; rw [pair_comm] at h
              exact (mem_sdiff.mp (hZW hzZ)).2 (mem_insert_of_mem (mem_nb.mpr h))
            have hvz : v ≠ z := fun e => not_self_nb z (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hv))).1)
            exact mem_union_right _ (mem_erase.mpr ⟨hvz, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩)
        have hle' := (card_le_card hsub).trans (card_union_le _ _)
        rw [nb_card hrem2, card_erase_of_mem (hZW hzZ), hW4] at hle'
        change rdeg M A z ≤ _ at hle'; omega
      exact ⟨hac2, htd1, hc0_not_pc, hzw0, hdegY3⟩
    have hWZ1 : (W \ Z).card = 1 := by rw [card_sdiff_of_subset hZW, hW4, hZ3]
    obtain ⟨wfree, hWfreeEq⟩ := card_eq_one.mp hWZ1
    have hwfreeW : wfree ∈ W := (mem_sdiff.mp (hWfreeEq ▸ mem_singleton_self wfree)).1
    have hwfreeNotZ : wfree ∉ Z := (mem_sdiff.mp (hWfreeEq ▸ mem_singleton_self wfree)).2
    have hWeq : W = {x0, z1, z2, wfree} := by
      ext v; constructor
      · intro hv; by_cases hvZ : v ∈ Z
        · rw [hZeq] at hvZ; rcases (show v = x0 ∨ v = z1 ∨ v = z2 by simpa using hvZ) with rfl | rfl | rfl <;> simp
        · have : v ∈ W \ Z := mem_sdiff.mpr ⟨hv, hvZ⟩
          rw [hWfreeEq] at this; simp [mem_singleton.mp this]
      · intro hv; rcases (show v = x0 ∨ v = z1 ∨ v = z2 ∨ v = wfree by simpa using hv) with rfl | rfl | rfl | rfl
        · exact hx0W
        · exact hZW hz1Z
        · exact hZW hz2Z
        · exact hwfreeW
    have hw0_cases : w0 = x0 ∨ w0 = wfree := by
      have h1 := hw0W; rw [hWeq] at h1
      rcases (show w0 = x0 ∨ w0 = z1 ∨ w0 = z2 ∨ w0 = wfree by simpa using h1) with h | h | h | h
      · exact Or.inl h
      · exact ((hzk_info z1 (Or.inl rfl)).2.2.2.1 h.symm).elim
      · exact ((hzk_info z2 (Or.inr rfl)).2.2.2.1 h.symm).elim
      · exact Or.inr h
    have hkill_if_out (z : V) (hz : z = z1 ∨ z = z2) (hzB₀ : z ∉ B₀.1)
        (hw0_is_x0 : w0 = x0) (hwfreeB₀ : wfree ∈ B₀.1) (hPY0 : PY.card = 0) : False := by
      have hinfo := hzk_info z hz
      have hc0_not_uz : c0 ∉ used c A z := fun hu => by
        rcases mem_union.mp hu with ht | hp
        · obtain ⟨T, hzT, hTc0⟩ := mem_tc.mp ht
          have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
            T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
          exact hzB₀ (hTB ▸ hzT)
        · exact hinfo.2.2.1 hp
      have hbd := color_cover_Y_bound hA c0 Y (nb E z ∩ Y) ∅ inter_subset_right
        (fun y hy => (mem_union.mp ((no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)) ▸ mem_univ c0)).resolve_left hc0_not_uz)
        (fun p hpA hpc0 y hyp hyY v hvp _ hvY => by
          exfalso
          have hvx : v ≠ x := fun e => by
            have hpeq : p = px := by
              by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) hxpx
            rw [hpeq, hpx_eq] at hyp
            rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl
            · exact hxY hyY
            · exact hw0Y hyY
          have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
          rw [hWeq] at hvW
          rcases (show v = x0 ∨ v = z1 ∨ v = z2 ∨ v = wfree by simpa using hvW) with hv0 | hv1 | hv2 | hwf
          · have hpeq : p = px := by
              by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (hv0 ▸ hvp) (by rw [hpx_eq, hw0_is_x0]; simp)
            rw [hpeq, hpx_eq] at hyp
            rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl
            · exact hxY hyY
            · exact hw0Y hyY
          · exact (hzk_info z1 (Or.inl rfl)).2.2.1 (mem_pc.mpr ⟨p, hpA, hv1 ▸ hvp, hpc0⟩)
          · exact (hzk_info z2 (Or.inr rfl)).2.2.1 (mem_pc.mpr ⟨p, hpA, hv2 ▸ hvp, hpc0⟩)
          · exact disjoint_left.mp ((hA.1 p hpA).2 B₀ (hB₀_c.trans hpc0.symm)) hwfreeB₀ (hwf ▸ hvp))
      rw [hcov_c0, inter_comm Y B₀.1, card_empty] at hbd
      change (nb E z ∩ Y).card ≤ (B₀.1 ∩ Y).card + 2 * PY.card + 0 at hbd
      have := hinfo.2.2.2.2; omega
    have hnot_both_in : ¬ (z1 ∈ B₀.1 ∧ z2 ∈ B₀.1) := fun ⟨h1, h2⟩ => by
      obtain ⟨j3, hj3F, hj3_3⟩ := hex_j3
      have hhit : ∀ T ∈ cblk c j3, (T.1 ∩ B₀.1).Nonempty := fun T hT => by
        obtain ⟨U', hU', hTU⟩ := rebalance_one hc hbal (T := T) (j := c0) (by rw [(mem_filter.mp hT).2, hj3_3, hc0_1])
        have hUB : U' = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega) U' hU' B₀ hB₀_mem
        exact hUB ▸ hTU
      choose f hf using hhit
      have hsub : (cblk c j3).image (fun T => if h : T ∈ cblk c j3 then f T h else x) ⊆ B₀.1 := fun v hv => by
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hv; rw [dif_pos hT]; exact (mem_inter.mp (hf T hT)).2
      have hinj : Set.InjOn (fun T => if h : T ∈ cblk c j3 then f T h else x) (cblk c j3) := by
        intro T1 h1' T2 h2' heq
        have h1'' := mem_coe.mp h1'; have h2'' := mem_coe.mp h2'; dsimp only at heq; rw [dif_pos h1'', dif_pos h2''] at heq
        by_contra hne
        exact hc T1 T2 hne ⟨f T1 h1'', mem_inter.mpr ⟨(mem_inter.mp (hf T1 h1'')).1, heq ▸ (mem_inter.mp (hf T2 h2'')).1⟩⟩
          ((mem_filter.mp h1'').2.trans (mem_filter.mp h2'').2.symm)
      have hcov3 : 3 ≤ (B₀.1 ∩ cover c j3).card := by
        have hsub2 : (cblk c j3).image (fun T => if h : T ∈ cblk c j3 then f T h else x) ⊆ B₀.1 ∩ cover c j3 := fun v hv => by
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hv; rw [dif_pos hT]
          exact mem_inter.mpr ⟨(mem_inter.mp (hf T hT)).2, mem_biUnion.mpr ⟨T, hT, (mem_inter.mp (hf T hT)).1⟩⟩
        have := card_le_card hsub2; rw [card_image_of_injOn hinj] at this; change csz c j3 ≤ _ at this; omega
      have hB₀4 : B₀.1.card ≤ 4 := QuadFrame.maxSize hL B₀.1 (QuadCore.subset hM (mem_filter.mp B₀.2).1)
      have hhit12 : z1 ∈ cover c j3 ∨ z2 ∈ cover c j3 := by
        by_contra! hneither
        have hsub3 : B₀.1 ∩ cover c j3 ⊆ (B₀.1.erase z1).erase z2 := fun v hv => by
          obtain ⟨hvB, hvC⟩ := mem_inter.mp hv
          refine mem_erase.mpr ⟨fun e => hneither.2 (e ▸ hvC), mem_erase.mpr ⟨fun e => hneither.1 (e ▸ hvC), hvB⟩⟩
        have hle := card_le_card hsub3
        rw [card_erase_of_mem (mem_erase.mpr ⟨hz12.symm, h2⟩), card_erase_of_mem h1] at hle; omega
      have hne_cj : c0 ≠ j3 := fun e => (mem_sdiff.mp hj3F).2 (e ▸ hc0U)
      rcases hhit12 with h1c | h2c
      · have htd2 : 2 ≤ td M z1 := by
          rw [← tc_card hc, ← card_pair hne_cj]
          exact card_le_card fun k hk => by
            rcases (show k = c0 ∨ k = j3 by simpa using hk) with rfl | hk2
            · exact mem_tc.mpr ⟨B₀, h1, hB₀_c⟩
            · rw [hk2]; exact mem_cover_iff.mp h1c
        have := (hzk_info z1 (Or.inl rfl)).2.1; omega
      · have htd2 : 2 ≤ td M z2 := by
          rw [← tc_card hc, ← card_pair hne_cj]
          exact card_le_card fun k hk => by
            rcases (show k = c0 ∨ k = j3 by simpa using hk) with rfl | hk2
            · exact mem_tc.mpr ⟨B₀, h2, hB₀_c⟩
            · rw [hk2]; exact mem_cover_iff.mp h2c
        have := (hzk_info z2 (Or.inr rfl)).2.1; omega
    have hz_not_B₀ (z z' : V) (hz : z = z1 ∨ z = z2) (hz' : z' = z1 ∨ z' = z2) (hzz' : z ≠ z') : z ∉ B₀.1 := by
      intro hzB₀
      have hz'B₀ : z' ∉ B₀.1 := fun h => by
        rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
        · exact hzz' rfl
        · exact hnot_both_in ⟨hzB₀, h⟩
        · exact hnot_both_in ⟨h, hzB₀⟩
        · exact hzz' rfl
      obtain ⟨j3, hj3F, hj3_3⟩ := hex_j3
      have hB₀4 : B₀.1.card = 4 := by
        have h3 := (mem_filter.mp B₀.2).2
        have h4 := QuadFrame.maxSize hL B₀.1 (QuadCore.subset hM (mem_filter.mp B₀.2).1)
        by_contra hne4
        have hj3_not : j3 ∉ tc c z := fun h => by
          have hne : c0 ≠ j3 := fun e => (mem_sdiff.mp hj3F).2 (e ▸ hc0U)
          have htd2 : 2 ≤ td M z := by
            rw [← tc_card hc, ← card_pair hne]
            exact card_le_card fun k hk => by
              rcases (show k = c0 ∨ k = j3 by simpa using hk) with rfl | hk2
              · exact mem_tc.mpr ⟨B₀, hzB₀, hB₀_c⟩
              · rw [hk2]; exact h
          have := (hzk_info z hz).2.1; omega
        have := pigeonhole_triple_not_size3 hc hbal hzB₀ (by omega) (hB₀_c.symm ▸ hc0_1) hj3_not
        omega
      have hB₀_sub : B₀.1 ⊆ (B₀.1 ∩ Y) ∪ ({z, wfree} : B) := fun v hv => by
        by_cases hvY : v ∈ Y
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
        · have hvx : v ≠ x := fun e => hxB₀ (e ▸ hv)
          have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
          rw [hWeq] at hvW
          rcases (show v = x0 ∨ v = z1 ∨ v = z2 ∨ v = wfree by simpa using hvW) with rfl | h1 | h2 | rfl
          · exact (hx0_not_B₀ hv).elim
          · rcases hz with rfl | rfl
            · exact mem_union_right _ (by simp [h1])
            · rcases hz' with rfl | rfl
              · exact (hz'B₀ (h1 ▸ hv)).elim
              · exact (hzz' rfl).elim
          · rcases hz with rfl | rfl
            · rcases hz' with rfl | rfl
              · exact (hzz' rfl).elim
              · exact (hz'B₀ (h2 ▸ hv)).elim
            · exact mem_union_right _ (by simp [h2])
          · exact mem_union_right _ (by simp)
      have hzwf : z ≠ wfree := fun e => hwfreeNotZ (e ▸ (by rcases hz with rfl | rfl; exact hz1Z; exact hz2Z))
      have hle4 := (card_le_card hB₀_sub).trans (card_union_le _ _)
      rw [hB₀4, card_pair hzwf] at hle4
      have hB₀Y2 : (B₀.1 ∩ Y).card = 2 := by omega
      have hPY0 : PY.card = 0 := by rw [hB₀Y2, show Nat.choose 2 2 = 1 by decide] at hmass_B₀; omega
      have hwfreeB₀ : wfree ∈ B₀.1 := by
        by_contra hnot
        have hsub' : B₀.1 ⊆ (B₀.1 ∩ Y) ∪ {z} := fun v hv => by
          rcases mem_union.mp (hB₀_sub hv) with h | h
          · exact mem_union_left _ h
          · rcases (show v = z ∨ v = wfree by simpa using h) with rfl | rfl
            · exact mem_union_right _ (mem_singleton_self _)
            · exact (hnot hv).elim
        have hle' := (card_le_card hsub').trans (card_union_le _ _)
        rw [hB₀4, hB₀Y2, card_singleton] at hle'; omega
      have hw0_x0 : w0 = x0 := hw0_cases.resolve_right (fun e => hw0B₀ (e ▸ hwfreeB₀))
      exact hkill_if_out z' hz' hz'B₀ hw0_x0 hwfreeB₀ hPY0
    have hz1_not_B₀ : z1 ∉ B₀.1 := hz_not_B₀ z1 z2 (Or.inl rfl) (Or.inr rfl) hz12
    have hz2_not_B₀ : z2 ∉ B₀.1 := hz_not_B₀ z2 z1 (Or.inr rfl) (Or.inl rfl) hz12.symm
    have hB₀_sub : B₀.1 ⊆ (B₀.1 ∩ Y) ∪ {wfree} := fun v hv => by
      by_cases hvY : v ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx : v ≠ x := fun e => hxB₀ (e ▸ hv)
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
        rw [hWeq] at hvW
        rcases (show v = x0 ∨ v = z1 ∨ v = z2 ∨ v = wfree by simpa using hvW) with rfl | rfl | rfl | rfl
        · exact (hx0_not_B₀ hv).elim
        · exact (hz1_not_B₀ hv).elim
        · exact (hz2_not_B₀ hv).elim
        · exact mem_union_right _ (mem_singleton_self _)
    have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2
    have hle := (card_le_card hB₀_sub).trans (card_union_le _ _)
    rw [card_singleton] at hle
    have hB₀Y2 : (B₀.1 ∩ Y).card = 2 := by omega
    have hPY0 : PY.card = 0 := by rw [hB₀Y2, show Nat.choose 2 2 = 1 by decide] at hmass_B₀; omega
    have hwfreeB₀ : wfree ∈ B₀.1 := by
      by_contra hnot
      have hsub' : B₀.1 ⊆ B₀.1 ∩ Y := fun v hv => by
        rcases mem_union.mp (hB₀_sub hv) with h | h
        · exact h
        · exact (hnot (mem_singleton.mp h ▸ hv)).elim
      have hle' := card_le_card hsub'; omega
    have hw0_x0 : w0 = x0 := hw0_cases.resolve_right (fun e => hw0B₀ (e ▸ hwfreeB₀))
    exact hkill_if_out z1 (Or.inl rfl) hz1_not_B₀ hw0_x0 hwfreeB₀ hPY0

private lemma rdeg7_ne_Z2_disj_edge {L M : S} (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) (hux2 : (used c A x).card = 2)
    (hx0Y : x0 ∉ nb (remaining M A) x)
    {z1 : V} (hz1x0 : z1 ≠ x0)
    (hZeq : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x) = {x0, z1})
    (hmiss : ∃ u ∈ used c A x, u ∉ used c A x0 ∨ u ∉ used c A z1) :
    Disjoint (nb (remaining M A) x0 ∩ nb (remaining M A) x)
      (nb (remaining M A) z1 ∩ nb (remaining M A) x) ∧
    ({x0, z1} : B) ∈ remaining M A := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let U := used c A x
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z := P.biUnion fun p => p.1 \ Y
  have hF4 : F.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux2]
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hxZ : x ∉ Z := fun h => (mem_sdiff.mp (hZW h)).2 (mem_insert_self _ _)
  change Z = {x0, z1} at hZeq
  have hx0Z : x0 ∈ Z := hZeq ▸ by simp
  have hz1Z : z1 ∈ Z := hZeq ▸ by simp
  have hz_r6 (z : V) (hz : z ∈ Z) : 6 ≤ rdeg M A z := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, _, he, hrw⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hrw
  have hdisj : Disjoint (nb E x0 ∩ Y) (nb E z1 ∩ Y) := by
    rw [disjoint_left]; intro y hy0 hy1
    obtain ⟨hyx0, hyY⟩ := mem_inter.mp hy0
    obtain ⟨hyz1, _⟩ := mem_inter.mp hy1
    have hFsuby : F ⊆ used c A y := fun i hiF =>
      (mem_union.mp ((no_add hA hmin (mem_nb.mp hyY)) ▸ mem_univ i)).resolve_left (mem_sdiff.mp hiF).2
    have hyx0_ne : y ≠ x0 := fun e => hx0Y (e ▸ hyY)
    have hay0 : (P.filter fun p => y ∈ p.1).card = 0 := by
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
      obtain ⟨hpP, hyp⟩ := mem_filter.mp hp
      obtain ⟨y', hy', z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hpP
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
      have hyy' : y = y' := by
        rw [he] at hyp; exact (show y = y' ∨ y = z by simpa using hyp).resolve_right (fun e => hzY' (e ▸ hyY))
      subst hyy'
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hpP, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
      rw [hZeq] at hzZ
      rcases (show z = x0 ∨ z = z1 by simpa using hzZ) with rfl | rfl
      · exact (mem_sdiff.mp (mem_nb.mp hyx0)).2 (mem_image.mpr ⟨p, (mem_filter.mp hpP).1, by rw [he, pair_comm]⟩)
      · exact (mem_sdiff.mp (mem_nb.mp hyz1)).2 (mem_image.mpr ⟨p, (mem_filter.mp hpP).1, by rw [he, pair_comm]⟩)
    have hpcF0 : (pc A y ∩ F).card = 0 := by
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
      obtain ⟨hipc, hiF⟩ := mem_inter.mp hi
      obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hipc
      have hpP : p ∈ P.filter fun p => y ∈ p.1 :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpi.symm ▸ hiF, ⟨y, mem_inter.mpr ⟨hyp, hyY⟩⟩⟩, hyp⟩
      have : 0 < (P.filter fun p => y ∈ p.1).card := card_pos.mpr ⟨p, hpP⟩
      omega
    have htd4 : 4 ≤ td M y := by
      have hsub : F ⊆ tc c y := fun i hiF => by
        rcases mem_union.mp (hFsuby hiF) with ht | hp
        · exact ht
        · exact (notMem_empty i (card_eq_zero.mp hpcF0 ▸ mem_inter.mpr ⟨hp, hiF⟩)).elim
      have hle := card_le_card hsub; rw [hF4, tc_card hc] at hle; exact hle
    obtain ⟨u, huU, hmiss_u⟩ := hmiss
    have huy : u ∈ used c A y := by
      rcases hmiss_u with h0 | h1
      · exact (mem_union.mp ((no_add hA hmin (mem_nb.mp hyx0)) ▸ mem_univ u)).resolve_left h0
      · exact (mem_union.mp ((no_add hA hmin (mem_nb.mp hyz1)) ▸ mem_univ u)).resolve_left h1
    have hused5 : 5 ≤ (used c A y).card := by
      have hsp := card_sdiff_add_card_inter (used c A y) U
      have h1 : used c A y \ U = F := by
        ext i; simp only [mem_sdiff, U, F, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hFsuby (mem_sdiff.mpr ⟨mem_univ i, h⟩), h⟩⟩
      have hpos1 : 1 ≤ (used c A y ∩ U).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨huy, huU⟩⟩
      rw [h1, hF4] at hsp; omega
    have hr3 : 3 ≤ rdeg M A y := by
      have hsub : ({x, x0, z1} : B) ⊆ nb E y := fun w hw => by
        rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa using hw) with rfl | rfl | rfl
        · exact mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyY)
        · exact mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyx0)
        · exact mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hyz1)
      have hxz1 : x ≠ z1 := fun e => hxZ (e ▸ hz1Z)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hxx0, hxz1]), card_pair hz1x0.symm, nb_card hrem2] at hle
      exact hle
    have hsp := residual_split hA y; have hbd := d_bound hM y; have huc := used_card hc hA y
    omega
  refine ⟨hdisj, ?_⟩
  by_contra hnotE
  have hdeg4 (v w : V) (hvZ : v ∈ Z) (hwZ : w ∈ Z) (hvw : v ≠ w) (he : ({v, w} : B) ∉ E) :
      4 ≤ (nb E v ∩ Y).card := by
    have hsub : nb E v ⊆ (nb E v ∩ Y) ∪ (W \ ({v, w} : B)) := fun u hu => by
      by_cases huY : u ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hu, huY⟩)
      · have hux : u ≠ x := fun e => by
          subst e; have h := mem_nb.mp hu; rw [pair_comm] at h
          exact (mem_sdiff.mp (hZW hvZ)).2 (mem_insert_of_mem (mem_nb.mpr h))
        have huW : u ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hux, huY]⟩
        have huv : u ≠ v := fun e => not_self_nb v (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hu))).1)
        have huw : u ≠ w := fun e => he (e ▸ mem_nb.mp hu)
        exact mem_union_right _ (mem_sdiff.mpr ⟨huW, by simp [huv, huw]⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [nb_card hrem2, card_sdiff_of_subset (by intro u hu; rcases (show u = v ∨ u = w by simpa using hu) with rfl | rfl; exact hZW hvZ; exact hZW hwZ),
      hW4, card_pair hvw] at hle
    have := hz_r6 v hvZ; change rdeg M A v ≤ _ at hle; omega
  have h4x0 := hdeg4 x0 z1 hx0Z hz1Z hz1x0.symm hnotE
  have h4z1 := hdeg4 z1 x0 hz1Z hx0Z hz1x0 (by rwa [pair_comm])
  have hun : (nb E x0 ∩ Y) ∪ (nb E z1 ∩ Y) ⊆ Y := union_subset inter_subset_right inter_subset_right
  have hle := card_le_card hun
  rw [card_union_of_disjoint hdisj, hY7] at hle
  omega

private lemma no_rdeg7_ne_Z2_ge2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) (hux2 : (used c A x).card = 2)
    (hUge2 : ∀ i ∈ used c A x, 2 ≤ csz c i)
    (hx0Y : x0 ∉ nb (remaining M A) x)
    {z1 : V} (hz1x0 : z1 ≠ x0)
    (hZeq : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x) = {x0, z1}) :
    False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let U := used c A x
  let R := (Triples M).attach.filter fun b => c b ∈ F
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z := P.biUnion fun p => p.1 \ Y
  let PY := (Pairs M).filter fun e => e ⊆ Y
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hxZ : x ∉ Z := fun h => (mem_sdiff.mp (hZW h)).2 (mem_insert_self _ _)
  change Z = {x0, z1} at hZeq
  have hx0Z : x0 ∈ Z := hZeq ▸ by simp
  have hz1Z : z1 ∈ Z := hZeq ▸ by simp
  have hx0W : x0 ∈ W := hZW hx0Z
  have hz1W : z1 ∈ W := hZW hz1Z
  have hxz1 : x ≠ z1 := fun e => hxZ (e ▸ hz1Z)
  let pz (z : V) := P.filter fun p => z ∈ p.1
  have hz_info (z : V) (hz : z ∈ Z) :
      1 ≤ (pz z).card ∧ (pz z).card ≤ ac A z ∧ 6 ≤ rdeg M A z ∧
      (z ≠ x0 → (pz z).card ≤ 2 ∧ (used c A z).card ≤ 3) ∧
      (z = x0 → (pz z).card ≤ 3) := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, _, he, hrw⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hpos1 : 1 ≤ (pz z).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have hsub : pz z ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    have hle : (pz z).card ≤ ac A z := card_le_card hsub
    have hsp := residual_split hA z
    refine ⟨hpos1, hle, hrw, fun hzx0 => ?_, fun hzx0 => ?_⟩
    · have := huniq z hzx0; have := rdeg_add_used_le_of_pd hM hc hA this (by omega); omega
    · subst hzx0; omega
  have hpz_sum : P.card = (pz x0).card + (pz z1).card := by
    have hun : P = Z.biUnion pz := by
      ext p; simp only [mem_biUnion, pz, mem_filter]
      exact ⟨fun hp => by
        obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
        have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
        exact ⟨z, mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩, hp, by simp [he]⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    conv_lhs => rw [hun]
    rw [card_biUnion (fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro p hpa hpb
      obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hpa).1
      have haY : a ∉ Y := fun h => (mem_sdiff.mp (hZW ha)).2 (mem_insert_of_mem h)
      have hbY : b ∉ Y := fun h => (mem_sdiff.mp (hZW hb)).2 (mem_insert_of_mem h)
      have hae : a ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpa).2
      have hbe : b ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpb).2
      have haz : a = z := (show a = y ∨ a = z by simpa using hae).resolve_left (fun e => haY (e ▸ hy))
      have hbz : b = z := (show b = y ∨ b = z by simpa using hbe).resolve_left (fun e => hbY (e ▸ hy))
      exact hab (haz.trans hbz.symm))]
    rw [hZeq, sum_pair hz1x0.symm]
  have hsumU4 : 4 ≤ ∑ i ∈ U, csz c i := by
    calc 4 = ∑ _i ∈ U, 2 := by rw [sum_const, smul_eq_mul, hux2]
      _ ≤ ∑ i ∈ U, csz c i := sum_le_sum fun i hi => hUge2 i hi
  have hm_eq : R.card + ∑ i ∈ U, csz c i = (Triples M).card := by
    have hReq : R.card = ∑ j ∈ F, csz c j := by
      have heq : R = F.biUnion (cblk c) := by ext b; simp [R, cblk]
      rw [heq, card_biUnion (fun a _ b _ hab => by
        change Disjoint (cblk c a) (cblk c b)
        rw [disjoint_left]; intro T hTa hTb
        exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    have hsp := sum_sdiff (subset_univ F) (f := csz c)
    have hcomp : (univ : Finset I) \ F = U := by ext j; simp [F, U]
    rw [hcomp] at hsp
    have htot := sum_csz_eq c
    change (∑ j ∈ U, csz c j) + ∑ j ∈ F, csz c j = ∑ j : I, csz c j at hsp
    omega
  have hlc := large_count hL hM
  have hmass0 := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 ∅ (by simp)
  simp only [sum_empty, add_zero] at hmass0
  change PY.card + 35 ≤ 2 * P.card + 3 * R.card at hmass0
  have hpz0_le3 := (hz_info x0 hx0Z).2.2.2.2 rfl
  have hpz1_le2 := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.1
  have hP_le5 : P.card ≤ 5 := by omega
  have hR9 : R.card = 9 := by omega
  have hm13 : (Triples M).card = 13 := by omega
  have hsumU_eq4 : ∑ i ∈ U, csz c i = 4 := by omega
  obtain ⟨c0, c1, hc01, hUeq⟩ := card_eq_two.mp hux2
  have hc0U : c0 ∈ U := by change c0 ∈ used c A x; rw [hUeq]; simp
  have hc1U : c1 ∈ U := by change c1 ∈ used c A x; rw [hUeq]; simp
  have hc0_2 : csz c c0 = 2 := by
    have h1 := hUge2 c0 hc0U; have h2 := hUge2 c1 hc1U
    have hs := hsumU_eq4; change ∑ i ∈ used c A x, csz c i = 4 at hs
    rw [hUeq, sum_pair hc01] at hs; omega
  have hc1_2 : csz c c1 = 2 := by
    have h1 := hUge2 c0 hc0U; have h2 := hUge2 c1 hc1U
    have hs := hsumU_eq4; change ∑ i ∈ used c A x, csz c i = 4 at hs
    rw [hUeq, sum_pair hc01] at hs; omega
  have hdegY3 (z : V) (hz : z ∈ Z) : 3 ≤ (nb E z ∩ Y).card := by
    have hsub : nb E z ⊆ (nb E z ∩ Y) ∪ (W.erase z) := fun v hv => by
      by_cases hvY : v ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx : v ≠ x := fun e => by
          subst e; have h := mem_nb.mp hv; rw [pair_comm] at h
          exact (mem_sdiff.mp (hZW hz)).2 (mem_insert_of_mem (mem_nb.mpr h))
        have hvz : v ≠ z := fun e => not_self_nb z (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hv))).1)
        exact mem_union_right _ (mem_erase.mpr ⟨hvz, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [nb_card hrem2, card_erase_of_mem (hZW hz), hW4] at hle
    have := (hz_info z hz).2.2.1; change rdeg M A z ≤ _ at hle; omega
  by_cases hP4 : P.card = 4
  ·
    let HU := cblk c c0 ∪ cblk c c1
    have hmassU := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 HU (fun b hb => by
      rcases mem_union.mp hb with h | h
      · exact (mem_filter.mp h).2.symm ▸ hc0U
      · exact (mem_filter.mp h).2.symm ▸ hc1U)
    change PY.card + (∑ b ∈ HU, (b.1 ∩ Y).card.choose 2) + 35 ≤ 2 * P.card + 3 * R.card at hmassU
    have hPY0 : PY.card = 0 := by omega
    have hsum_ch0 : ∑ b ∈ HU, (b.1 ∩ Y).card.choose 2 = 0 := by omega
    have hbY1 (u : I) (hu : u ∈ U) (b : ↑(Triples M)) (hb : b ∈ cblk c u) : (b.1 ∩ Y).card ≤ 1 := by
      have hbHU : b ∈ HU := by
        change u ∈ used c A x at hu; rw [hUeq] at hu
        rcases (show u = c0 ∨ u = c1 by simpa using hu) with rfl | rfl
        · exact mem_union_left _ hb
        · exact mem_union_right _ hb
      have h0 : (b.1 ∩ Y).card.choose 2 = 0 := by
        have hle := single_le_sum (f := fun b : ↑(Triples M) => (b.1 ∩ Y).card.choose 2) (fun _ _ => Nat.zero_le _) hbHU
        omega
      by_contra! hge2
      have := Nat.choose_le_choose 2 hge2; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
    have hcovY2 (u : I) (hu : u ∈ U) : (Y ∩ cover c u).card ≤ 2 := by
      rw [cover_inter_card_eq_sum hc u Y]
      have hcsz2 : csz c u = 2 := by
        change u ∈ used c A x at hu; rw [hUeq] at hu
        rcases (show u = c0 ∨ u = c1 by simpa using hu) with rfl | rfl; exact hc0_2; exact hc1_2
      calc ∑ b ∈ cblk c u, (b.1 ∩ Y).card
          ≤ ∑ _b ∈ cblk c u, 1 := sum_le_sum fun b hb => hbY1 u hu b hb
        _ = 2 := by rw [sum_const, smul_eq_mul, mul_one]; exact hcsz2
    have hcovXW4 (u : I) (hu : u ∈ U) : 4 ≤ (cover c u ∩ insert x W).card := by
      have heq : (cover c u ∩ insert x W).card = ∑ b ∈ cblk c u, (b.1 ∩ insert x W).card := by
        rw [inter_comm]; exact cover_inter_card_eq_sum hc u (insert x W)
      rw [heq]
      have hcsz2 : csz c u = 2 := by
        change u ∈ used c A x at hu; rw [hUeq] at hu
        rcases (show u = c0 ∨ u = c1 by simpa using hu) with rfl | rfl; exact hc0_2; exact hc1_2
      have hpt (b : ↑(Triples M)) (hb : b ∈ cblk c u) : 2 ≤ (b.1 ∩ insert x W).card := by
        have hsub : b.1 ⊆ (b.1 ∩ Y) ∪ (b.1 ∩ insert x W) := fun v hv => by
          by_cases hvY : v ∈ Y
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
          · by_cases hvx : v = x
            · exact mem_union_right _ (mem_inter.mpr ⟨hv, by simp [hvx]⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩)⟩)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        have h3 : 3 ≤ b.1.card := (mem_filter.mp b.2).2
        have h1 := hbY1 u hu b hb; omega
      calc 4 = ∑ _b ∈ cblk c u, 2 := by rw [sum_const, smul_eq_mul, mul_comm]; change 4 = 2 * csz c u; omega
        _ ≤ ∑ b ∈ cblk c u, (b.1 ∩ insert x W).card := sum_le_sum hpt
    have hkill_u (v : V) (hvZ : v ∈ Z) (u : I) (huU : u ∈ U) (hu_not : u ∉ used c A v) : False := by
      have hvXW : v ∈ insert x W := mem_insert_of_mem (hZW hvZ)
      have hv_not_cov : v ∉ cover c u := fun h => hu_not (mem_union_left _ (mem_cover_iff.mp h))
      have hsub : cover c u ∩ insert x W ⊆ (insert x W).erase v := fun w hw =>
        mem_erase.mpr ⟨fun e => hv_not_cov (e ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
      have hXW5 : (insert x W).card = 5 := by
        rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)), hW4]
      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvXW, hXW5]; exact hcovXW4 u huU)
      have hbd := color_cover_Y_bound hA u Y (nb E v ∩ Y) ∅ inter_subset_right
        (fun y hy => (mem_union.mp ((no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)) ▸ mem_univ u)).resolve_left hu_not)
        (fun p hpA hpu y _ _ w hwp _ hwY => by
          exfalso
          have hwXW : w ∈ insert x W := by
            by_cases hwx : w = x; · simp [hwx]
            · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩)
          have hwv : w ≠ v := fun e => hu_not (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hwp, hpu⟩))
          have hwcov : w ∈ cover c u := (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hwv, hwXW⟩)).1
          obtain ⟨T, hTu, hwT⟩ := mem_biUnion.mp hwcov
          exact disjoint_left.mp ((hA.1 p hpA).2 T ((mem_filter.mp hTu).2.trans hpu.symm)) hwT hwp)
      rw [card_empty] at hbd
      change (nb E v ∩ Y).card ≤ (Y ∩ cover c u).card + 2 * PY.card + 0 at hbd
      have := hdegY3 v hvZ; have := hcovY2 u huU; omega
    have htdx0 : td M x0 ≤ 1 := by have := d_bound hM x0; omega
    have hex_u0 : ∃ u ∈ U, u ∉ tc c x0 := by
      by_contra! hall
      have hle := card_le_card (show U ⊆ tc c x0 from fun i hi => hall i hi)
      rw [tc_card hc] at hle; change (used c A x).card ≤ td M x0 at hle; omega
    obtain ⟨u0, hu0U, hu0_not_tc0⟩ := hex_u0
    by_cases hpz0_3 : (pz x0).card = 3
    · have hspx0 := residual_split hA x0; have hr0 := (hz_info x0 hx0Z).2.2.1; have hle0 := (hz_info x0 hx0Z).2.1
      have hac0_3 : ac A x0 = 3 := by omega
      have hpz0_eq : pz x0 = ai A x0 := eq_of_subset_of_card_le
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
        (by change ac A x0 ≤ (pz x0).card; omega)
      have hu0_not_pc0 : u0 ∉ pc A x0 := fun hp => by
        obtain ⟨q, hqA, hx0q, hqu⟩ := mem_pc.mp hp
        have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩
        rw [← hpz0_eq] at hq_ai
        exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqu ▸ hu0U)
      exact hkill_u x0 hx0Z u0 hu0U (fun h => (mem_union.mp h).elim hu0_not_tc0 hu0_not_pc0)
    ·
      have hpz1_2 : (pz z1).card = 2 := by omega
      have hsp1 := residual_split hA z1; have hr1 := (hz_info z1 hz1Z).2.2.1; have hle1 := (hz_info z1 hz1Z).2.1
      have hpd1 := huniq z1 hz1x0
      have hac1_2 : ac A z1 = 2 := by omega
      have huz1_3 := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.2
      have huc1 := used_card hc hA z1
      have htd1 : td M z1 ≤ 1 := by omega
      have hpz1_eq : pz z1 = ai A z1 := eq_of_subset_of_card_le
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
        (by change ac A z1 ≤ (pz z1).card; omega)
      have hex_u1 : ∃ u ∈ U, u ∉ tc c z1 := by
        by_contra! hall
        have hle := card_le_card (show U ⊆ tc c z1 from fun i hi => hall i hi)
        rw [tc_card hc] at hle; change (used c A x).card ≤ td M z1 at hle; omega
      obtain ⟨u1, hu1U, hu1_not_tc1⟩ := hex_u1
      have hu1_not_pc1 : u1 ∉ pc A z1 := fun hp => by
        obtain ⟨q, hqA, hz1q, hqu⟩ := mem_pc.mp hp
        have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩
        rw [← hpz1_eq] at hq_ai
        exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqu ▸ hu1U)
      exact hkill_u z1 hz1Z u1 hu1U (fun h => (mem_union.mp h).elim hu1_not_tc1 hu1_not_pc1)
  ·
    have hP5 : P.card = 5 := by omega
    have hpz0_3 : (pz x0).card = 3 := by omega
    have hpz1_2 : (pz z1).card = 2 := by omega
    have hspx0 := residual_split hA x0; have hr0_ge := (hz_info x0 hx0Z).2.2.1; have hle0 := (hz_info x0 hx0Z).2.1
    have hac0_3 : ac A x0 = 3 := by omega
    have hr0_6 : rdeg M A x0 = 6 := by omega
    have hsp1 := residual_split hA z1; have hr1_ge := (hz_info z1 hz1Z).2.2.1; have hle1 := (hz_info z1 hz1Z).2.1
    have hpd1 := huniq z1 hz1x0
    have hac1_2 : ac A z1 = 2 := by omega
    have hr1_6 : rdeg M A z1 = 6 := by omega
    have hpd1_8 : pd M z1 = 8 := by omega
    have hpz0_eq : pz x0 = ai A x0 := eq_of_subset_of_card_le
      (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
      (by change ac A x0 ≤ (pz x0).card; omega)
    have hpz1_eq : pz z1 = ai A z1 := eq_of_subset_of_card_le
      (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
      (by change ac A z1 ≤ (pz z1).card; omega)
    have hnot_pcU (v : V) (hv : v = x0 ∨ v = z1) (u : I) (huU : u ∈ U) : u ∉ pc A v := fun hp => by
      obtain ⟨q, hqA, hvq, hqu⟩ := mem_pc.mp hp
      rcases hv with hv0 | hv1
      · have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hv0 ▸ hvq⟩
        rw [← hpz0_eq] at hq_ai
        exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqu ▸ huU)
      · have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hv1 ▸ hvq⟩
        rw [← hpz1_eq] at hq_ai
        exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqu ▸ huU)
    have htdx0 : td M x0 ≤ 1 := by have := d_bound hM x0; omega
    have htdz1 : td M z1 ≤ 1 := by have := d_bound hM z1; omega
    let Ssub : B := {x, x0, z1}
    have hx_not_pair (v : V) (hv : v = x0 ∨ v = z1) : ({x, v} : B) ∉ Pairs M := fun hM_in => by
      have hvY : v ∉ Y := by rcases hv with rfl | rfl; exact hx0Y; exact fun h => (mem_sdiff.mp hz1W).2 (mem_insert_of_mem h)
      have hnotE : ({x, v} : B) ∉ E := fun hE => hvY (mem_nb.mpr hE)
      have hA_in : ({x, v} : B) ∈ A.image Prod.fst := by by_contra h; exact hnotE (mem_sdiff.mpr ⟨hM_in, h⟩)
      obtain ⟨q, hqA, hqe⟩ := mem_image.mp hA_in
      have hqu : q.2 ∈ U := mem_union_right _ (mem_pc.mpr ⟨q, hqA, hqe ▸ by simp, rfl⟩)
      exact hnot_pcU v hv q.2 hqu (mem_pc.mpr ⟨q, hqA, hqe ▸ by simp, rfl⟩)
    have hP_Ssub_le1 : ((Pairs M).filter fun e => e ⊆ Ssub).card ≤ 1 := by
      have hsub : ((Pairs M).filter fun e => e ⊆ Ssub) ⊆ {{x0, z1}} := fun e he => by
        obtain ⟨hePairs, heS⟩ := mem_filter.mp he
        have hxne : x ∉ e := fun hxe => by
          obtain ⟨w, hwx, hew⟩ := ends (pair2 hePairs) hxe
          have hwS : w ∈ Ssub := heS (by simp [hew])
          rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using hwS) with rfl | hwx0 | hwz1
          · exact hwx rfl
          · exact hx_not_pair x0 (Or.inl rfl) (hwx0 ▸ hew ▸ hePairs)
          · exact hx_not_pair z1 (Or.inr rfl) (hwz1 ▸ hew ▸ hePairs)
        have hsub01 : e ⊆ ({x0, z1} : B) := fun w hw => by
          have hwS := heS hw
          rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using hwS) with rfl | rfl | rfl
          · exact (hxne hw).elim
          · simp
          · simp
        exact mem_singleton.mpr (eq_of_subset_of_card_le hsub01 (by rw [pair2 hePairs, card_pair hz1x0.symm]))
      exact (card_le_card hsub).trans (card_singleton _).le
    have hsum_Ssub : ∑ v ∈ Ssub, pd M v = 7 + ac A x + 9 + 8 := by
      rw [show Ssub = {x, x0, z1} from rfl, sum_insert (by simp [hxx0, hxz1]),
        sum_insert (by simp [hz1x0.symm]), sum_singleton]
      have hspx := residual_split hA x; omega
    have hid := sum_pd_subset_le M Ssub hP_Ssub_le1
    have hspd := sum_pd_le hL hM
    let Pdisj := (Pairs M).filter fun e => Disjoint e Ssub
    have hacx_add_disj : ac A x + Pdisj.card ≤ 1 := by
      change 2 * (∑ v ∈ Ssub, pd M v) + 2 * Pdisj.card ≤ (∑ v : V, pd M v) + 2 * 1 at hid
      omega
    have hbY_le2 (b : ↑(Triples M)) (hbU : c b ∈ U) : (b.1 ∩ Y).card ≤ 2 := by
      have hm1 := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 {b} (by
        intro t ht; rw [mem_singleton.mp ht]; exact hbU)
      rw [sum_singleton] at hm1
      change PY.card + (b.1 ∩ Y).card.choose 2 + 35 ≤ 2 * P.card + 3 * R.card at hm1
      by_contra! hge3
      have := Nat.choose_le_choose 2 hge3; rw [show Nat.choose 3 2 = 3 by decide] at this; omega
    by_cases hacx0 : ac A x = 0
    ·
      have htc_eq : tc c x = U := by
        have huc := used_card hc hA x; have htc := tc_card hc x
        exact eq_of_subset_of_card_le subset_union_left (by change (used c A x).card ≤ (tc c x).card; omega)
      obtain ⟨B01, hxB01, hB01c⟩ := mem_tc.mp (htc_eq.symm ▸ hc0U)
      obtain ⟨B11, hxB11, hB11c⟩ := mem_tc.mp (htc_eq.symm ▸ hc1U)
      have hB01_sub : B01.1.erase x ⊆ W := fun w hw => by
        obtain ⟨hwx, hwB⟩ := mem_erase.mp hw
        have hwY : w ∉ Y := fun h => lin_disj_pair_triple hL hM hwx.symm hxB01 hwB (mem_sdiff.mp (mem_nb.mp h)).1
        exact mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
      have hB11_sub : B11.1.erase x ⊆ W := fun w hw => by
        obtain ⟨hwx, hwB⟩ := mem_erase.mp hw
        have hwY : w ∉ Y := fun h => lin_disj_pair_triple hL hM hwx.symm hxB11 hwB (mem_sdiff.mp (mem_nb.mp h)).1
        exact mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
      have hB01_ne_B11 : B01 ≠ B11 := fun e => hc01 (hB01c.symm.trans ((congrArg c e).trans hB11c))
      have hdisjW : Disjoint (B01.1.erase x) (B11.1.erase x) := disjoint_left.mpr fun w hw0 hw1 => by
        have hlin := QuadFrame.linear hL B01.1 (QuadCore.subset hM (mem_filter.mp B01.2).1)
          B11.1 (QuadCore.subset hM (mem_filter.mp B11.2).1) (fun e => hB01_ne_B11 (Subtype.ext e))
        have h2 : ({x, w} : B) ⊆ B01.1 ∩ B11.1 := fun v hv => by
          rcases (show v = x ∨ v = w by simpa using hv) with rfl | rfl
          · exact mem_inter.mpr ⟨hxB01, hxB11⟩
          · exact mem_inter.mpr ⟨(mem_erase.mp hw0).2, (mem_erase.mp hw1).2⟩
        have hle := card_le_card h2; rw [card_pair (mem_erase.mp hw0).1.symm] at hle; omega
      have hB01_ge2 : 2 ≤ (B01.1.erase x).card := by rw [card_erase_of_mem hxB01]; have := (mem_filter.mp B01.2).2; omega
      have hB11_ge2 : 2 ≤ (B11.1.erase x).card := by rw [card_erase_of_mem hxB11]; have := (mem_filter.mp B11.2).2; omega
      have hW_eq_un : B01.1.erase x ∪ B11.1.erase x = W := eq_of_subset_of_card_le (union_subset hB01_sub hB11_sub) (by
        rw [card_union_of_disjoint hdisjW, hW4]; omega)
      have hB01_mem : B01 ∈ cblk c c0 := mem_filter.mpr ⟨mem_attach _ _, hB01c⟩
      have hB11_mem : B11 ∈ cblk c c1 := mem_filter.mpr ⟨mem_attach _ _, hB11c⟩
      obtain ⟨B02, hB02eq⟩ := card_eq_one.mp (show ((cblk c c0).erase B01).card = 1 by
        change (cblk c c0).card = 2 at hc0_2; rw [card_erase_of_mem hB01_mem, hc0_2])
      obtain ⟨B12, hB12eq⟩ := card_eq_one.mp (show ((cblk c c1).erase B11).card = 1 by
        change (cblk c c1).card = 2 at hc1_2; rw [card_erase_of_mem hB11_mem, hc1_2])
      have hB02_mem : B02 ∈ cblk c c0 := (mem_erase.mp (hB02eq ▸ mem_singleton_self B02)).2
      have hB12_mem : B12 ∈ cblk c c1 := (mem_erase.mp (hB12eq ▸ mem_singleton_self B12)).2
      have hB02_c : c B02 = c0 := (mem_filter.mp hB02_mem).2
      have hB12_c : c B12 = c1 := (mem_filter.mp hB12_mem).2
      have hcov0Y : Y ∩ cover c c0 = B02.1 ∩ Y := by
        ext v; simp only [mem_inter, cover, mem_biUnion]
        constructor
        · rintro ⟨hvY, T, hT, hvT⟩
          have hTne : T ≠ B01 := fun e => by
            subst e
            have hvx : v ≠ x := fun e2 => hxY (e2 ▸ hvY)
            exact (mem_sdiff.mp (hB01_sub (mem_erase.mpr ⟨hvx, hvT⟩))).2 (mem_insert_of_mem hvY)
          have hTeq : T = B02 := mem_singleton.mp (hB02eq ▸ mem_erase.mpr ⟨hTne, hT⟩)
          exact ⟨hTeq ▸ hvT, hvY⟩
        · rintro ⟨hvB, hvY⟩; exact ⟨hvY, B02, hB02_mem, hvB⟩
      have hcov1Y : Y ∩ cover c c1 = B12.1 ∩ Y := by
        ext v; simp only [mem_inter, cover, mem_biUnion]
        constructor
        · rintro ⟨hvY, T, hT, hvT⟩
          have hTne : T ≠ B11 := fun e => by
            subst e
            have hvx : v ≠ x := fun e2 => hxY (e2 ▸ hvY)
            exact (mem_sdiff.mp (hB11_sub (mem_erase.mpr ⟨hvx, hvT⟩))).2 (mem_insert_of_mem hvY)
          have hTeq : T = B12 := mem_singleton.mp (hB12eq ▸ mem_erase.mpr ⟨hTne, hT⟩)
          exact ⟨hTeq ▸ hvT, hvY⟩
        · rintro ⟨hvB, hvY⟩; exact ⟨hvY, B12, hB12_mem, hvB⟩
      have hdegY4_of_blk (v : V) (hv : v = x0 ∨ v = z1) (T : ↑(Triples M)) (hvT : v ∈ T.1.erase x)
          (hTsub : T.1.erase x ⊆ W) (hTge2 : 2 ≤ (T.1.erase x).card) : 4 ≤ (nb E v ∩ Y).card := by
        obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((T.1.erase x).erase v).card by rw [card_erase_of_mem hvT]; omega)
        have hvw : w ≠ v := (mem_erase.mp hw).1
        have hwT : w ∈ T.1.erase x := (mem_erase.mp hw).2
        have hvW : v ∈ W := hTsub hvT
        have hwW : w ∈ W := hTsub hwT
        have hnotE : ({v, w} : B) ∉ E := fun hE =>
          lin_disj_pair_triple hL hM hvw.symm (mem_erase.mp hvT).2 (mem_erase.mp hwT).2 (mem_sdiff.mp hE).1
        have hsub : nb E v ⊆ (nb E v ∩ Y) ∪ ((W.erase v).erase w) := fun a ha => by
          by_cases haY : a ∈ Y
          · exact mem_union_left _ (mem_inter.mpr ⟨ha, haY⟩)
          · have hax : a ≠ x := fun e => by
              subst e; have h := mem_nb.mp ha; rw [pair_comm] at h
              exact (mem_sdiff.mp hvW).2 (mem_insert_of_mem (mem_nb.mpr h))
            have haW : a ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hax, haY]⟩
            have hav : a ≠ v := fun e => not_self_nb v (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ ha))).1)
            have haw : a ≠ w := fun e => hnotE (e ▸ mem_nb.mp ha)
            exact mem_union_right _ (mem_erase.mpr ⟨haw, mem_erase.mpr ⟨hav, haW⟩⟩)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [nb_card hrem2, card_erase_of_mem (mem_erase.mpr ⟨hvw, hwW⟩), card_erase_of_mem hvW, hW4] at hle
        have hr6 : 6 ≤ rdeg M A v := by rcases hv with rfl | rfl; exact hr0_6.ge; exact hr1_6.ge
        change rdeg M A v ≤ _ at hle; omega
      have hUpair_disj (u : I) (huU : u ∈ U) (p : Entry) (hpA : p ∈ A) (hpu : p.2 = u) : p.1 ∈ Pdisj := by
        refine mem_filter.mpr ⟨(hA.1 p hpA).1, disjoint_left.mpr fun v hvp hvS => ?_⟩
        rcases (show v = x ∨ v = x0 ∨ v = z1 by simpa [Ssub] using hvS) with hvx | hvx0 | hvz1
        · have : 0 < ac A x := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, hvx ▸ hvp⟩⟩; omega
        · exact hnot_pcU x0 (Or.inl rfl) u huU (mem_pc.mpr ⟨p, hpA, hvx0 ▸ hvp, hpu⟩)
        · exact hnot_pcU z1 (Or.inr rfl) u huU (mem_pc.mpr ⟨p, hpA, hvz1 ▸ hvp, hpu⟩)
      have hex_zero_A : (A.filter fun p => p.2 = c0).card = 0 ∨ (A.filter fun p => p.2 = c1).card = 0 := by
        by_contra! hboth
        obtain ⟨p0, hp0⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.1)
        obtain ⟨p1, hp1⟩ := card_pos.mp (Nat.pos_of_ne_zero hboth.2)
        have hp0A := (mem_filter.mp hp0).1; have hp0c := (mem_filter.mp hp0).2
        have hp1A := (mem_filter.mp hp1).1; have hp1c := (mem_filter.mp hp1).2
        have hpne : p0 ≠ p1 := fun e => hc01 (hp0c.symm.trans ((congrArg Prod.snd e).trans hp1c))
        have hene : p0.1 ≠ p1.1 := (hA.2 p0 hp0A p1 hp1A hpne).1
        have hsub : ({p0.1, p1.1} : Finset B) ⊆ Pdisj := fun e he => by
          rcases (show e = p0.1 ∨ e = p1.1 by simpa using he) with rfl | rfl
          · exact hUpair_disj c0 hc0U p0 hp0A hp0c
          · exact hUpair_disj c1 hc1U p1 hp1A hp1c
        have hle := card_le_card hsub; rw [card_pair hene] at hle; omega
      have hkill_zero (u : I) (hu : u = c0 ∨ u = c1) (hzero : (A.filter fun p => p.2 = u).card = 0)
          (v : V) (hv : v = x0 ∨ v = z1) (huv : u ∉ used c A v) : False := by
        have hvW : v ∈ W := by rcases hv with rfl | rfl; exact hx0W; exact hz1W
        have h4 : 4 ≤ (nb E v ∩ Y).card := by
          rcases mem_union.mp (hW_eq_un.symm ▸ hvW) with h0 | h1
          · exact hdegY4_of_blk v hv B01 h0 hB01_sub hB01_ge2
          · exact hdegY4_of_blk v hv B11 h1 hB11_sub hB11_ge2
        have hsub : nb E v ∩ Y ⊆ Y ∩ cover c u := fun y hy => by
          obtain ⟨hyv, hyY⟩ := mem_inter.mp hy
          have huy : u ∈ used c A y := (mem_union.mp ((no_add hA hmin (mem_nb.mp hyv)) ▸ mem_univ u)).resolve_left huv
          rcases mem_union.mp huy with ht | hp
          · exact mem_inter.mpr ⟨hyY, mem_cover_iff.mpr ht⟩
          · obtain ⟨p, hpA, _, hpu⟩ := mem_pc.mp hp
            have : 0 < (A.filter fun p => p.2 = u).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, hpu⟩⟩
            omega
        have hle := card_le_card hsub
        rcases hu with rfl | rfl
        · rw [hcov0Y] at hle; have := hbY_le2 B02 (hB02_c.symm ▸ hc0U); omega
        · rw [hcov1Y] at hle; have := hbY_le2 B12 (hB12_c.symm ▸ hc1U); omega
      have hx0_in := mem_union.mp (hW_eq_un.symm ▸ hx0W)
      have hz1_in := mem_union.mp (hW_eq_un.symm ▸ hz1W)
      have hmiss_other (v : V) (hv : v = x0 ∨ v = z1) (u u' : I) (hu : u ∈ U) (hu' : u' ∈ U) (hne : u ≠ u')
          (htc : u ∈ tc c v) : u' ∉ used c A v := fun h => by
        rcases mem_union.mp h with ht' | hp'
        · have htd2 : 2 ≤ td M v := by
            rw [← tc_card hc, ← card_pair hne]
            exact card_le_card fun k hk => by rcases (show k = u ∨ k = u' by simpa using hk) with rfl | rfl <;> assumption
          rcases hv with rfl | rfl <;> omega
        · exact hnot_pcU v hv u' hu' hp'
      rcases hx0_in with hx0_0 | hx0_1 <;> rcases hz1_in with hz1_0 | hz1_1
      ·
        have hnot01 : ({x0, z1} : B) ∉ Pairs M := fun hP =>
          lin_disj_pair_triple hL hM hz1x0.symm (mem_erase.mp hx0_0).2 (mem_erase.mp hz1_0).2 hP
        have hP_Ssub0 : ((Pairs M).filter fun e => e ⊆ Ssub).card ≤ 0 := by
          refine Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he => ?_))
          obtain ⟨hePairs, heS⟩ := mem_filter.mp he
          have hxne : x ∉ e := fun hxe => by
            obtain ⟨w, hwx, hew⟩ := ends (pair2 hePairs) hxe
            rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using heS (by simp [hew])) with rfl | hwx0 | hwz1
            · exact hwx rfl
            · exact hx_not_pair x0 (Or.inl rfl) (hwx0 ▸ hew ▸ hePairs)
            · exact hx_not_pair z1 (Or.inr rfl) (hwz1 ▸ hew ▸ hePairs)
          have hsub01 : e ⊆ ({x0, z1} : B) := fun w hw => by
            rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using heS hw) with rfl | rfl | rfl
            · exact (hxne hw).elim
            · simp
            · simp
          exact hnot01 ((eq_of_subset_of_card_le hsub01 (by rw [pair2 hePairs, card_pair hz1x0.symm])) ▸ hePairs)
        have hid0 := sum_pd_subset_le M Ssub hP_Ssub0
        change 2 * (∑ v ∈ Ssub, pd M v) + 2 * Pdisj.card ≤ (∑ v : V, pd M v) + 2 * 0 at hid0
        have hPdisj0 : Pdisj.card = 0 := by omega
        have hc1_zero : (A.filter fun p => p.2 = c1).card = 0 :=
          card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp =>
            notMem_empty p.1 (card_eq_zero.mp hPdisj0 ▸ hUpair_disj c1 hc1U p (mem_filter.mp hp).1 (mem_filter.mp hp).2))
        exact hkill_zero c1 (Or.inr rfl) hc1_zero x0 (Or.inl rfl)
          (hmiss_other x0 (Or.inl rfl) c0 c1 hc0U hc1U hc01 (mem_tc.mpr ⟨B01, (mem_erase.mp hx0_0).2, hB01c⟩))
      · rcases hex_zero_A with hz0 | hz1
        · exact hkill_zero c0 (Or.inl rfl) hz0 z1 (Or.inr rfl)
            (hmiss_other z1 (Or.inr rfl) c1 c0 hc1U hc0U hc01.symm (mem_tc.mpr ⟨B11, (mem_erase.mp hz1_1).2, hB11c⟩))
        · exact hkill_zero c1 (Or.inr rfl) hz1 x0 (Or.inl rfl)
            (hmiss_other x0 (Or.inl rfl) c0 c1 hc0U hc1U hc01 (mem_tc.mpr ⟨B01, (mem_erase.mp hx0_0).2, hB01c⟩))
      · rcases hex_zero_A with hz0 | hz1
        · exact hkill_zero c0 (Or.inl rfl) hz0 x0 (Or.inl rfl)
            (hmiss_other x0 (Or.inl rfl) c1 c0 hc1U hc0U hc01.symm (mem_tc.mpr ⟨B11, (mem_erase.mp hx0_1).2, hB11c⟩))
        · exact hkill_zero c1 (Or.inr rfl) hz1 z1 (Or.inr rfl)
            (hmiss_other z1 (Or.inr rfl) c0 c1 hc0U hc1U hc01 (mem_tc.mpr ⟨B01, (mem_erase.mp hz1_0).2, hB01c⟩))
      · have hnot01 : ({x0, z1} : B) ∉ Pairs M := fun hP =>
          lin_disj_pair_triple hL hM hz1x0.symm (mem_erase.mp hx0_1).2 (mem_erase.mp hz1_1).2 hP
        have hP_Ssub0 : ((Pairs M).filter fun e => e ⊆ Ssub).card ≤ 0 := by
          refine Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he => ?_))
          obtain ⟨hePairs, heS⟩ := mem_filter.mp he
          have hxne : x ∉ e := fun hxe => by
            obtain ⟨w, hwx, hew⟩ := ends (pair2 hePairs) hxe
            rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using heS (by simp [hew])) with rfl | hwx0 | hwz1
            · exact hwx rfl
            · exact hx_not_pair x0 (Or.inl rfl) (hwx0 ▸ hew ▸ hePairs)
            · exact hx_not_pair z1 (Or.inr rfl) (hwz1 ▸ hew ▸ hePairs)
          have hsub01 : e ⊆ ({x0, z1} : B) := fun w hw => by
            rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using heS hw) with rfl | rfl | rfl
            · exact (hxne hw).elim
            · simp
            · simp
          exact hnot01 ((eq_of_subset_of_card_le hsub01 (by rw [pair2 hePairs, card_pair hz1x0.symm])) ▸ hePairs)
        have hid0 := sum_pd_subset_le M Ssub hP_Ssub0
        change 2 * (∑ v ∈ Ssub, pd M v) + 2 * Pdisj.card ≤ (∑ v : V, pd M v) + 2 * 0 at hid0
        have hPdisj0 : Pdisj.card = 0 := by omega
        have hc0_zero : (A.filter fun p => p.2 = c0).card = 0 :=
          card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp =>
            notMem_empty p.1 (card_eq_zero.mp hPdisj0 ▸ hUpair_disj c0 hc0U p (mem_filter.mp hp).1 (mem_filter.mp hp).2))
        exact hkill_zero c0 (Or.inl rfl) hc0_zero x0 (Or.inl rfl)
          (hmiss_other x0 (Or.inl rfl) c1 c0 hc1U hc0U hc01.symm (mem_tc.mpr ⟨B11, (mem_erase.mp hx0_1).2, hB11c⟩))
    ·
      have hacx1 : ac A x = 1 := by omega
      have hPdisj0 : Pdisj.card = 0 := by omega
      have htdx1 : td M x = 1 := by have := used_card hc hA x; omega
      obtain ⟨ut, hut_tc⟩ := card_pos.mp (show 0 < (tc c x).card by rw [tc_card hc]; omega)
      have hutU : ut ∈ U := mem_union_left _ hut_tc
      have hUer1 : (U.erase ut).card = 1 := by rw [card_erase_of_mem hutU, hux2]
      obtain ⟨up, hUer_eq⟩ := card_eq_one.mp hUer1
      have hupU : up ∈ U := (mem_erase.mp (hUer_eq ▸ mem_singleton_self up)).2
      have hup_ne_ut : up ≠ ut := (mem_erase.mp (hUer_eq ▸ mem_singleton_self up)).1
      have hup_not_tc : up ∉ tc c x := fun h => by
        have : 2 ≤ td M x := by
          rw [← tc_card hc, ← card_pair hup_ne_ut]
          exact card_le_card fun k hk => by rcases (show k = up ∨ k = ut by simpa using hk) with rfl | rfl <;> assumption
        omega
      have hup_pc : up ∈ pc A x := (mem_union.mp hupU).resolve_left hup_not_tc
      obtain ⟨px, hpxA, hxpx, hpx_up⟩ := mem_pc.mp hup_pc
      obtain ⟨w0, hxw0, hpx_eq⟩ := ends (pair2 (hA.1 px hpxA).1) hxpx
      have hw0Y : w0 ∉ Y := fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨px, hpxA, hpx_eq⟩)
      have hw0W : w0 ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hxw0, hw0Y]⟩
      have hw0x0 : w0 ≠ x0 := fun e => hnot_pcU x0 (Or.inl rfl) up hupU (mem_pc.mpr ⟨px, hpxA, e ▸ by simp [hpx_eq], hpx_up⟩)
      have hw0z1 : w0 ≠ z1 := fun e => hnot_pcU z1 (Or.inr rfl) up hupU (mem_pc.mpr ⟨px, hpxA, e ▸ by simp [hpx_eq], hpx_up⟩)
      have hut_zero : ∀ p ∈ A, p.2 ≠ ut := fun p hpA hpu => by
        have hdisj : Disjoint p.1 Ssub := disjoint_left.mpr fun v hvp hvS => by
          rcases (show v = x ∨ v = x0 ∨ v = z1 by simpa [Ssub] using hvS) with hvx | hvx0 | hvz1
          · obtain ⟨T, hxT, hTc⟩ := mem_tc.mp hut_tc
            exact disjoint_left.mp ((hA.1 p hpA).2 T (hTc.trans hpu.symm)) hxT (hvx ▸ hvp)
          · exact hnot_pcU x0 (Or.inl rfl) ut hutU (mem_pc.mpr ⟨p, hpA, hvx0 ▸ hvp, hpu⟩)
          · exact hnot_pcU z1 (Or.inr rfl) ut hutU (mem_pc.mpr ⟨p, hpA, hvz1 ▸ hvp, hpu⟩)
        exact notMem_empty p.1 (card_eq_zero.mp hPdisj0 ▸ mem_filter.mpr ⟨(hA.1 p hpA).1, hdisj⟩)
      obtain ⟨Bt1, hxBt1, hBt1c⟩ := mem_tc.mp hut_tc
      have hBt1_mem : Bt1 ∈ cblk c ut := mem_filter.mpr ⟨mem_attach _ _, hBt1c⟩
      have hut_2 : csz c ut = 2 := by
        change ut ∈ used c A x at hutU; rw [hUeq] at hutU
        rcases (show ut = c0 ∨ ut = c1 by simpa using hutU) with rfl | rfl; exact hc0_2; exact hc1_2
      obtain ⟨Bt2, hBt2eq⟩ := card_eq_one.mp (show ((cblk c ut).erase Bt1).card = 1 by
        change (cblk c ut).card = 2 at hut_2; rw [card_erase_of_mem hBt1_mem, hut_2])
      have hBt2_mem : Bt2 ∈ cblk c ut := (mem_erase.mp (hBt2eq ▸ mem_singleton_self Bt2)).2
      have hBt2c : c Bt2 = ut := (mem_filter.mp hBt2_mem).2
      have hut_in_tc (v : V) (hv : v = x0 ∨ v = z1) : ut ∈ tc c v := by
        by_contra hnot
        have hnotu : ut ∉ used c A v := fun h => (mem_union.mp h).elim hnot (hnot_pcU v hv ut hutU)
        have hsub : nb E v ∩ Y ⊆ Bt2.1 ∩ Y := fun y hy => by
          obtain ⟨hyv, hyY⟩ := mem_inter.mp hy
          have huy : ut ∈ used c A y := (mem_union.mp ((no_add hA hmin (mem_nb.mp hyv)) ▸ mem_univ ut)).resolve_left hnotu
          rcases mem_union.mp huy with ht | hp
          · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
            have hTne : T ≠ Bt1 := fun e => by
              subst e
              exact lin_disj_pair_triple hL hM (fun (e2 : x = y) => hxY (e2.symm ▸ hyY)) hxBt1 hyT (mem_sdiff.mp (mem_nb.mp hyY)).1
            have hTeq : T = Bt2 := mem_singleton.mp (hBt2eq ▸ mem_erase.mpr ⟨hTne, mem_filter.mpr ⟨mem_attach _ _, hTc⟩⟩)
            exact mem_inter.mpr ⟨hTeq ▸ hyT, hyY⟩
          · obtain ⟨p, hpA, _, hpu⟩ := mem_pc.mp hp
            exact (hut_zero p hpA hpu).elim
        have hle := card_le_card hsub
        have hvZ : v ∈ Z := by rcases hv with rfl | rfl; exact hx0Z; exact hz1Z
        have := hdegY3 v hvZ; have := hbY_le2 Bt2 (hBt2c.symm ▸ hutU); omega
      have hx0_ut := hut_in_tc x0 (Or.inl rfl)
      have hz1_ut := hut_in_tc z1 (Or.inr rfl)
      have hup_not_cov (v : V) (hv : v = x0 ∨ v = z1) : v ∉ cover c up := fun h => by
        have htd2 : 2 ≤ td M v := by
          rw [← tc_card hc, ← card_pair hup_ne_ut]
          exact card_le_card fun k hk => by
            rcases (show k = up ∨ k = ut by simpa using hk) with rfl | rfl
            · exact mem_cover_iff.mp h
            · rcases hv with rfl | rfl; exact hx0_ut; exact hz1_ut
        rcases hv with rfl | rfl <;> omega
      have hup_2 : csz c up = 2 := by
        change up ∈ used c A x at hupU; rw [hUeq] at hupU
        rcases (show up = c0 ∨ up = c1 by simpa using hupU) with rfl | rfl; exact hc0_2; exact hc1_2
      have hcov_up_ge6 : 6 ≤ (cover c up).card := by
        have heq : (cover c up).card = ∑ b ∈ cblk c up, b.1.card := by
          simpa only [univ_inter, inter_univ] using cover_inter_card_eq_sum hc up (univ : B)
        rw [heq]
        calc 6 = ∑ _b ∈ cblk c up, 3 := by rw [sum_const, smul_eq_mul, mul_comm]; change 6 = 3 * csz c up; omega
          _ ≤ ∑ b ∈ cblk c up, b.1.card := sum_le_sum fun b _ => (mem_filter.mp b.2).2
      have hcov_up_sub : cover c up ⊆ (Y ∩ cover c up) ∪ (((W.erase x0).erase z1).erase w0) := fun v hv => by
        by_cases hvY : v ∈ Y
        · exact mem_union_left _ (mem_inter.mpr ⟨hvY, hv⟩)
        · obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv
          have hvx : v ≠ x := fun e => disjoint_left.mp ((hA.1 px hpxA).2 T ((mem_filter.mp hT).2.trans hpx_up.symm)) (e ▸ hvT) hxpx
          have hvw0 : v ≠ w0 := fun e => disjoint_left.mp ((hA.1 px hpxA).2 T ((mem_filter.mp hT).2.trans hpx_up.symm)) (e ▸ hvT) (by simp [hpx_eq])
          have hvx0 : v ≠ x0 := fun e => hup_not_cov x0 (Or.inl rfl) (e ▸ hv)
          have hvz1 : v ≠ z1 := fun e => hup_not_cov z1 (Or.inr rfl) (e ▸ hv)
          have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
          exact mem_union_right _ (mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, hvW⟩⟩⟩)
      have hle6 := (card_le_card hcov_up_sub).trans (card_union_le _ _)
      rw [card_erase_of_mem (mem_erase.mpr ⟨hw0z1, mem_erase.mpr ⟨hw0x0, hw0W⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hz1x0, hz1W⟩), card_erase_of_mem hx0W, hW4] at hle6
      have hle4 : (Y ∩ cover c up).card ≤ 4 := by
        rw [cover_inter_card_eq_sum hc up Y]
        calc ∑ b ∈ cblk c up, (b.1 ∩ Y).card
            ≤ ∑ _b ∈ cblk c up, 2 := sum_le_sum fun b hb => hbY_le2 b ((mem_filter.mp hb).2.symm ▸ hupU)
          _ = 4 := by rw [sum_const, smul_eq_mul, mul_comm]; change 2 * csz c up = 4; omega
      omega

set_option maxHeartbeats 1200000 in
private lemma no_rdeg7_ne_Z2_csz1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    {c : Paint M 6} (hc : Proper c)
    (hbal : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i) (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hxx0 : x ≠ x0) (hrx7 : rdeg M A x = 7) (hux2 : (used c A x).card = 2)
    (htc2 : ∀ i ∈ tc c x, 2 ≤ csz c i)
    (hUex1 : ∃ c0 ∈ used c A x, csz c c0 = 1)
    (hx0Y : x0 ∉ nb (remaining M A) x)
    {z1 : V} (hz1x0 : z1 ≠ x0)
    (hZeq : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x) = {x0, z1}) :
    False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let F := (univ : Finset I) \ used c A x
  let U := used c A x
  let R := (Triples M).attach.filter fun b => c b ∈ F
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  let Z := P.biUnion fun p => p.1 \ Y
  let PY := (Pairs M).filter fun e => e ⊆ Y
  have hF4 : F.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux2]
  have hY7 : Y.card = 7 := by rw [nb_card hrem2]; exact hrx7
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW4 : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY7]
  have hZW : Z ⊆ W := by
    intro z hz; obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hxZ : x ∉ Z := fun h => (mem_sdiff.mp (hZW h)).2 (mem_insert_self _ _)
  have hZeq' : Z = {x0, z1} := hZeq
  have hx0Z : x0 ∈ Z := hZeq' ▸ by simp
  have hz1Z : z1 ∈ Z := hZeq' ▸ by simp
  have hx0W : x0 ∈ W := hZW hx0Z
  have hz1W : z1 ∈ W := hZW hz1Z
  have hxz1 : x ≠ z1 := fun e => hxZ (e ▸ hz1Z)
  let pz (z : V) := P.filter fun p => z ∈ p.1
  have hz_info (z : V) (hz : z ∈ Z) :
      1 ≤ (pz z).card ∧ (pz z).card ≤ ac A z ∧ 6 ≤ rdeg M A z ∧
      (z ≠ x0 → (pz z).card ≤ 2 ∧ (used c A z).card ≤ 3) ∧
      (z = x0 → (pz z).card ≤ 3) := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, _, he, hrw⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hpos1 : 1 ≤ (pz z).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have hsub : pz z ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    have hle : (pz z).card ≤ ac A z := card_le_card hsub
    have hsp := residual_split hA z
    refine ⟨hpos1, hle, hrw, fun hzx0 => ?_, fun hzx0 => ?_⟩
    · have := huniq z hzx0; have := rdeg_add_used_le_of_pd hM hc hA this (by omega); omega
    · subst hzx0; omega
  have hpz_sum : P.card = (pz x0).card + (pz z1).card := by
    have hun : P = Z.biUnion pz := by
      ext p; simp only [mem_biUnion, pz, mem_filter]
      exact ⟨fun hp => by
        obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
        have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
        exact ⟨z, mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩, hp, by simp [he]⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    conv_lhs => rw [hun]
    rw [card_biUnion (fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro p hpa hpb
      obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hpa).1
      have haY : a ∉ Y := fun h => (mem_sdiff.mp (hZW ha)).2 (mem_insert_of_mem h)
      have hbY : b ∉ Y := fun h => (mem_sdiff.mp (hZW hb)).2 (mem_insert_of_mem h)
      have hae : a ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpa).2
      have hbe : b ∈ ({y, z} : B) := he ▸ (mem_filter.mp hpb).2
      have haz : a = z := (show a = y ∨ a = z by simpa using hae).resolve_left (fun e => haY (e ▸ hy))
      have hbz : b = z := (show b = y ∨ b = z by simpa using hbe).resolve_left (fun e => hbY (e ▸ hy))
      exact hab (haz.trans hbz.symm))]
    rw [hZeq', sum_pair hz1x0.symm]
  obtain ⟨c0, hc0U, hc0_1⟩ := hUex1
  have hc0_not_tc : c0 ∉ tc c x := fun h => by have := htc2 c0 h; omega
  have hc0_pc : c0 ∈ pc A x := (mem_union.mp hc0U).resolve_left hc0_not_tc
  have hUer1 : (U.erase c0).card = 1 := by rw [card_erase_of_mem hc0U, hux2]
  obtain ⟨c1, hUer_eq⟩ := card_eq_one.mp hUer1
  have hc1U : c1 ∈ U := (mem_erase.mp (hUer_eq ▸ mem_singleton_self c1)).2
  have hc10 : c1 ≠ c0 := (mem_erase.mp (hUer_eq ▸ mem_singleton_self c1)).1
  have hUeq : U = {c0, c1} := by
    ext i; constructor
    · intro hi; by_cases h : i = c0; · simp [h]
      · have : i ∈ U.erase c0 := mem_erase.mpr ⟨h, hi⟩
        rw [hUer_eq] at this; simp [mem_singleton.mp this]
    · intro hi; rcases (show i = c0 ∨ i = c1 by simpa using hi) with rfl | rfl; exact hc0U; exact hc1U
  have htdx1 : 1 ≤ td M x := by
    have hsp := residual_split hA x; have huc := used_card hc hA x; have hpd := huniq x hxx0; omega
  have hc1_tc : c1 ∈ tc c x := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (tc c x).card by rw [tc_card hc]; omega)
    have hiU : i ∈ U := mem_union_left _ hi; rw [hUeq] at hiU
    rcases (show i = c0 ∨ i = c1 by simpa using hiU) with rfl | rfl
    · exact (hc0_not_tc hi).elim
    · exact hi
  have hc1_ge2 : 2 ≤ csz c c1 := htc2 c1 hc1_tc
  have hc1_le3 : csz c c1 ≤ 3 := hcsz3 c1
  have hacx1 : ac A x = 1 := by
    obtain ⟨px0, hpx0A, hxpx0, _⟩ := mem_pc.mp hc0_pc
    have hge1 : 1 ≤ ac A x := card_pos.mpr ⟨px0, mem_filter.mpr ⟨hpx0A, hxpx0⟩⟩
    have hsp := residual_split hA x; have hpd := huniq x hxx0; omega
  have hpdx8 : pd M x = 8 := by have := residual_split hA x; omega
  obtain ⟨px, hpxA, hxpx, hpxc0⟩ := mem_pc.mp hc0_pc
  obtain ⟨w0, hxw0, hpx_eq⟩ := ends (pair2 (hA.1 px hpxA).1) hxpx
  have hw0Y : w0 ∉ Y := fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨px, hpxA, hpx_eq⟩)
  have hw0W : w0 ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hxw0, hw0Y]⟩
  obtain ⟨B₀, hB₀_eq⟩ := card_eq_one.mp hc0_1
  have hB₀_mem : B₀ ∈ cblk c c0 := hB₀_eq ▸ mem_singleton_self B₀
  have hB₀_c : c B₀ = c0 := (mem_filter.mp hB₀_mem).2
  have hcov_c0 : cover c c0 = B₀.1 := by ext v; simp [cover, hB₀_eq]
  have hxB₀ : x ∉ B₀.1 := fun h => disjoint_left.mp ((hA.1 px hpxA).2 B₀ (hB₀_c.trans hpxc0.symm)) h hxpx
  have hw0B₀ : w0 ∉ B₀.1 := fun h => disjoint_left.mp ((hA.1 px hpxA).2 B₀ (hB₀_c.trans hpxc0.symm)) h (by simp [hpx_eq])
  obtain ⟨B₁, hxB₁, hB₁c⟩ := mem_tc.mp hc1_tc
  have hB₁_mem : B₁ ∈ cblk c c1 := mem_filter.mpr ⟨mem_attach _ _, hB₁c⟩
  have hB₁_sub : B₁.1.erase x ⊆ W := fun w hw => by
    obtain ⟨hwx, hwB⟩ := mem_erase.mp hw
    have hwY : w ∉ Y := fun h => lin_disj_pair_triple hL hM hwx.symm hxB₁ hwB (mem_sdiff.mp (mem_nb.mp h)).1
    exact mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
  have hB₁_ge2 : 2 ≤ (B₁.1.erase x).card := by rw [card_erase_of_mem hxB₁]; have := (mem_filter.mp B₁.2).2; omega
  have hReq_sum : R.card = ∑ j ∈ F, csz c j := by
    have heq : R = F.biUnion (cblk c) := by ext b; simp [R, cblk]
    rw [heq, card_biUnion (fun a _ b _ hab => by
      change Disjoint (cblk c a) (cblk c b)
      rw [disjoint_left]; intro T hTa hTb
      exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
    rfl
  have hm_eq : R.card + (1 + csz c c1) = (Triples M).card := by
    have hsp := sum_sdiff (subset_univ F) (f := csz c)
    have hcomp : (univ : Finset I) \ F = U := by ext j; simp [F, U]
    rw [hcomp, hUeq, sum_pair hc10.symm, hc0_1] at hsp
    have htot := sum_csz_eq c
    change (1 + csz c c1) + ∑ j ∈ F, csz c j = ∑ j : I, csz c j at hsp; omega
  have hlc := large_count hL hM
  have hmass0 := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 ∅ (by simp)
  simp only [sum_empty, add_zero] at hmass0
  change PY.card + 35 ≤ 2 * P.card + 3 * R.card at hmass0
  have hpz0_le3 := (hz_info x0 hx0Z).2.2.2.2 rfl
  have hpz1_le2 := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.1
  have hpz0_pos := (hz_info x0 hx0Z).1; have hpz1_pos := (hz_info z1 hz1Z).1
  have hR_ge9 : 9 ≤ R.card := by omega
  have hR_le10 : R.card ≤ 10 := by omega
  have hm_ge12 : 12 ≤ (Triples M).card := by omega
  have hex_j3 : ∃ j3 ∈ F, csz c j3 = 3 := by
    by_contra! hle2
    have h8 : ∑ j ∈ F, csz c j ≤ 8 := by
      calc ∑ j ∈ F, csz c j ≤ ∑ _j ∈ F, 2 := sum_le_sum fun j hj => by have := hcsz3 j; have := hle2 j hj; omega
        _ = 8 := by rw [sum_const, smul_eq_mul, hF4]
    omega
  have htdx0 : td M x0 ≤ 1 := by have := d_bound hM x0; omega
  have hx0_not_B₀ : x0 ∉ B₀.1 := by
    intro hx0B₀
    have htd1 : 1 ≤ td M x0 := card_pos.mpr ⟨B₀.1, mem_filter.mpr ⟨B₀.2, hx0B₀⟩⟩
    have hqd0 : (M.filter fun b => b.card = 4 ∧ x0 ∈ b).card = 0 := by have := d_bound_quad hM x0; omega
    have hB₀3 : B₀.1.card = 3 := by
      have h3 := (mem_filter.mp B₀.2).2
      have h4 := QuadFrame.maxSize hL B₀.1 (QuadCore.subset hM (mem_filter.mp B₀.2).1)
      by_contra hne3
      have : 0 < (M.filter fun b => b.card = 4 ∧ x0 ∈ b).card :=
        card_pos.mpr ⟨B₀.1, mem_filter.mpr ⟨(mem_filter.mp B₀.2).1, by omega, hx0B₀⟩⟩
      omega
    obtain ⟨j3, hj3F, hj3_3⟩ := hex_j3
    have hj3_not : j3 ∉ tc c x0 := fun h => by
      have hne : c0 ≠ j3 := fun e => (mem_sdiff.mp hj3F).2 (e ▸ hc0U)
      have htd2 : 2 ≤ td M x0 := by
        rw [← tc_card hc, ← card_pair hne]
        exact card_le_card fun k hk => by
          rcases (show k = c0 ∨ k = j3 by simpa using hk) with rfl | hk2
          · exact mem_tc.mpr ⟨B₀, hx0B₀, hB₀_c⟩
          · rw [hk2]; exact h
      omega
    have := pigeonhole_triple_not_size3 hc hbal hx0B₀ hB₀3 (hB₀_c.symm ▸ hc0_1) hj3_not; omega
  have hdegY3 (z : V) (hz : z ∈ Z) : 3 ≤ (nb E z ∩ Y).card := by
    have hsub : nb E z ⊆ (nb E z ∩ Y) ∪ (W.erase z) := fun v hv => by
      by_cases hvY : v ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx : v ≠ x := fun e => by
          subst e; have h := mem_nb.mp hv; rw [pair_comm] at h
          exact (mem_sdiff.mp (hZW hz)).2 (mem_insert_of_mem (mem_nb.mpr h))
        have hvz : v ≠ z := fun e => not_self_nb z (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hv))).1)
        exact mem_union_right _ (mem_erase.mpr ⟨hvz, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [nb_card hrem2, card_erase_of_mem (hZW hz), hW4] at hle
    have := (hz_info z hz).2.2.1; change rdeg M A z ≤ _ at hle; omega
  have hW_cov_of_B2Y1 (B₂ : ↑(Triples M)) (hB₂_mem : B₂ ∈ (cblk c c1).erase B₁) (hB₂Y1 : (B₂.1 ∩ Y).card ≤ 1) :
      W = B₁.1.erase x ∪ (B₂.1 ∩ W) ∧ Disjoint (B₁.1.erase x) (B₂.1 ∩ W) ∧ 2 ≤ (B₂.1 ∩ W).card := by
    have hB₁₂ : B₂ ≠ B₁ := (mem_erase.mp hB₂_mem).1
    have hB₂c : c B₂ = c1 := (mem_filter.mp (mem_erase.mp hB₂_mem).2).2
    have hdisj12 : Disjoint B₂.1 B₁.1 := disjoint_left.mpr fun v hv2 hv1 =>
      hc B₂ B₁ hB₁₂ ⟨v, mem_inter.mpr ⟨hv2, hv1⟩⟩ (hB₂c.trans hB₁c.symm)
    have hB₂_sub : B₂.1 ⊆ (B₂.1 ∩ Y) ∪ (B₂.1 ∩ W) := fun v hv => by
      by_cases hvY : v ∈ Y
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
      · have hvx : v ≠ x := fun e => disjoint_left.mp hdisj12 hv (e ▸ hxB₁)
        exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩)
    have hB₂W2 : 2 ≤ (B₂.1 ∩ W).card := by
      have h3 : 3 ≤ B₂.1.card := (mem_filter.mp B₂.2).2
      have hle := (card_le_card hB₂_sub).trans (card_union_le _ _); omega
    have hdisjW : Disjoint (B₁.1.erase x) (B₂.1 ∩ W) := disjoint_left.mpr fun v hv1 hv2 =>
      disjoint_left.mp hdisj12 (mem_inter.mp hv2).1 (mem_erase.mp hv1).2
    have hWeq : B₁.1.erase x ∪ (B₂.1 ∩ W) = W :=
      eq_of_subset_of_card_le (union_subset hB₁_sub inter_subset_right) (by rw [card_union_of_disjoint hdisjW, hW4]; omega)
    exact ⟨hWeq.symm, hdisjW, hB₂W2⟩
  have hW_cov_kill_disj (B₂ : ↑(Triples M)) (hB₂_mem : B₂ ∈ (cblk c c1).erase B₁) (hB₂Y1 : (B₂.1 ∩ Y).card ≤ 1)
      (hdisjY : Disjoint (nb E x0 ∩ Y) (nb E z1 ∩ Y)) (h01E : ({x0, z1} : B) ∈ E) : False := by
    obtain ⟨hWeq, _, hB₂W2⟩ := hW_cov_of_B2Y1 B₂ hB₂_mem hB₂Y1
    have hdeg4_blk (v : V) (hvZ : v ∈ Z) : 4 ≤ (nb E v ∩ Y).card := by
      have hvW : v ∈ W := hZW hvZ
      have hex_p : ∃ w ∈ W, w ≠ v ∧ ({v, w} : B) ∉ E := by
        rcases mem_union.mp (hWeq ▸ hvW) with h1 | h2
        · obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((B₁.1.erase x).erase v).card by rw [card_erase_of_mem h1]; omega)
          exact ⟨w, hB₁_sub (mem_erase.mp hw).2, (mem_erase.mp hw).1, fun hE =>
            lin_disj_pair_triple hL hM (mem_erase.mp hw).1.symm (mem_erase.mp h1).2 (mem_erase.mp (mem_erase.mp hw).2).2 (mem_sdiff.mp hE).1⟩
        · obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((B₂.1 ∩ W).erase v).card by rw [card_erase_of_mem h2]; omega)
          exact ⟨w, (mem_inter.mp (mem_erase.mp hw).2).2, (mem_erase.mp hw).1, fun hE =>
            lin_disj_pair_triple hL hM (mem_erase.mp hw).1.symm (mem_inter.mp h2).1 (mem_inter.mp (mem_erase.mp hw).2).1 (mem_sdiff.mp hE).1⟩
      obtain ⟨w, hwW, hvw, hnotE⟩ := hex_p
      have hsub : nb E v ⊆ (nb E v ∩ Y) ∪ ((W.erase v).erase w) := fun a ha => by
        by_cases haY : a ∈ Y
        · exact mem_union_left _ (mem_inter.mpr ⟨ha, haY⟩)
        · have hax : a ≠ x := fun e => by
            subst e; have h := mem_nb.mp ha; rw [pair_comm] at h
            exact (mem_sdiff.mp hvW).2 (mem_insert_of_mem (mem_nb.mpr h))
          have haW : a ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hax, haY]⟩
          have hav : a ≠ v := fun e => not_self_nb v (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ ha))).1)
          have haw : a ≠ w := fun e => hnotE (e ▸ mem_nb.mp ha)
          exact mem_union_right _ (mem_erase.mpr ⟨haw, mem_erase.mpr ⟨hav, haW⟩⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [nb_card hrem2, card_erase_of_mem (mem_erase.mpr ⟨hvw, hwW⟩), card_erase_of_mem hvW, hW4] at hle
      have := (hz_info v hvZ).2.2.1; change rdeg M A v ≤ _ at hle; omega
    have h4x0 := hdeg4_blk x0 hx0Z; have h4z1 := hdeg4_blk z1 hz1Z
    have hle := card_le_card (union_subset (inter_subset_right (s₁ := nb E x0) (s₂ := Y)) (inter_subset_right (s₁ := nb E z1) (s₂ := Y)))
    rw [card_union_of_disjoint hdisjY, hY7] at hle; omega
  have hB₀_quad_of_z1 (hz1B₀ : z1 ∈ B₀.1) (hex_j : ∃ j ∈ F, csz c j = 3 ∧ j ∉ tc c z1) :
      B₀.1.card = 4 ∧ td M z1 = 1 := by
    obtain ⟨j, _, hj3, hj_not⟩ := hex_j
    have hB₀4 : B₀.1.card = 4 := by
      have h3 := (mem_filter.mp B₀.2).2
      have h4 := QuadFrame.maxSize hL B₀.1 (QuadCore.subset hM (mem_filter.mp B₀.2).1)
      by_contra hne4
      have := pigeonhole_triple_not_size3 hc hbal hz1B₀ (by omega) (hB₀_c.symm ▸ hc0_1) hj_not; omega
    have htd1 : 1 ≤ td M z1 := card_pos.mpr ⟨B₀.1, mem_filter.mpr ⟨B₀.2, hz1B₀⟩⟩
    have hqd1 : 1 ≤ (M.filter fun b => b.card = 4 ∧ z1 ∈ b).card :=
      card_pos.mpr ⟨B₀.1, mem_filter.mpr ⟨(mem_filter.mp B₀.2).1, hB₀4, hz1B₀⟩⟩
    have hpd7 : 7 ≤ pd M z1 := by
      have := residual_split hA z1; have := (hz_info z1 hz1Z).2.2.1; have := (hz_info z1 hz1Z).2.1; omega
    have hdb := d_bound_quad hM z1
    exact ⟨hB₀4, by omega⟩
  obtain ⟨B₂, hB₂_er⟩ := card_pos.mp (show 0 < ((cblk c c1).erase B₁).card by
    rw [card_erase_of_mem hB₁_mem]; change 0 < csz c c1 - 1; omega)
  have hB₂_mem : B₂ ∈ cblk c c1 := (mem_erase.mp hB₂_er).2
  have hB₂c : c B₂ = c1 := (mem_filter.mp hB₂_mem).2
  have hB₀₂_ne : B₀ ≠ B₂ := fun e => hc10.symm (hB₀_c.symm.trans ((congrArg c e).trans hB₂c))
  have hmass_02 := rdeg7_ne_mass_PY hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 {B₀, B₂} (fun b hb => by
    rcases (show b = B₀ ∨ b = B₂ by simpa using hb) with rfl | rfl
    · exact hB₀_c.symm ▸ hc0U
    · exact hB₂c.symm ▸ hc1U)
  rw [sum_pair hB₀₂_ne] at hmass_02
  change PY.card + ((B₀.1 ∩ Y).card.choose 2 + (B₂.1 ∩ Y).card.choose 2) + 35 ≤ 2 * P.card + 3 * R.card at hmass_02
  by_cases hR9 : R.card = 9
  ·
    by_cases hP4 : P.card = 4
    ·
      have hPY0 : PY.card = 0 := by omega
      have hB₀Y1 : (B₀.1 ∩ Y).card ≤ 1 := by
        by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
      have hB₂Y1 : (B₂.1 ∩ Y).card ≤ 1 := by
        by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
      obtain ⟨hWeq, _, _⟩ := hW_cov_of_B2Y1 B₂ hB₂_er hB₂Y1
      have hc1_tc_z1 : c1 ∈ tc c z1 := by
        rcases mem_union.mp (hWeq ▸ hz1W) with h1 | h2
        · exact mem_tc.mpr ⟨B₁, (mem_erase.mp h1).2, hB₁c⟩
        · exact mem_tc.mpr ⟨B₂, (mem_inter.mp h2).1, hB₂c⟩
      have hB₀_subW : B₀.1 \ Y ⊆ (W.erase x0).erase w0 := fun v hv => by
        obtain ⟨hvB, hvY⟩ := mem_sdiff.mp hv
        have hvx : v ≠ x := fun e => hxB₀ (e ▸ hvB)
        have hvx0 : v ≠ x0 := fun e => hx0_not_B₀ (e ▸ hvB)
        have hvw0 : v ≠ w0 := fun e => hw0B₀ (e ▸ hvB)
        exact mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩
      have hB₀W_ge2 : 2 ≤ (B₀.1 \ Y).card := by
        have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2
        have hsp := card_sdiff_add_card_inter B₀.1 Y; omega
      have hw0x0 : w0 ≠ x0 := fun e => by
        have hle := card_le_card hB₀_subW
        rw [e, erase_idem, card_erase_of_mem hx0W, hW4] at hle
        have hpz0_le2 : (pz x0).card ≤ 2 := by
          have hpx_ai : px ∈ ai A x0 := mem_filter.mpr ⟨hpxA, e ▸ by simp [hpx_eq]⟩
          have hpx_not : px ∉ pz x0 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hpxc0 ▸ hc0U)
          have hsub : insert px (pz x0) ⊆ ai A x0 := insert_subset hpx_ai fun q hq =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
          have hle' := card_le_card hsub; rw [card_insert_of_notMem hpx_not] at hle'
          have := residual_split hA x0; have := (hz_info x0 hx0Z).2.2.1; change _ ≤ ac A x0 at hle'; omega
        have hpz1_2 : (pz z1).card = 2 := by omega
        have hsp1 := residual_split hA z1; have hr1 := (hz_info z1 hz1Z).2.2.1; have hle1 := (hz_info z1 hz1Z).2.1
        have hpd1 := huniq z1 hz1x0; have hac1_2 : ac A z1 = 2 := by omega
        have huz1_3 := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.2; have huc1 := used_card hc hA z1
        have htd1 : td M z1 ≤ 1 := by omega
        have hpz1_eq : pz z1 = ai A z1 := eq_of_subset_of_card_le
          (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
          (by change ac A z1 ≤ (pz z1).card; omega)
        have hc0_not_u1 : c0 ∉ used c A z1 := fun hu => by
          rcases mem_union.mp hu with ht | hp
          · have htd2 : 2 ≤ td M z1 := by
              rw [← tc_card hc, ← card_pair hc10]
              exact card_le_card fun k hk => by rcases (show k = c1 ∨ k = c0 by simpa using hk) with rfl | rfl <;> assumption
            omega
          · obtain ⟨q, hqA, hz1q, hqc0⟩ := mem_pc.mp hp
            have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← hpz1_eq] at hq_ai
            exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
        obtain ⟨hdisjY, h01E⟩ := rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq ⟨c0, hc0U, Or.inr hc0_not_u1⟩
        exact hW_cov_kill_disj B₂ hB₂_er hB₂Y1 hdisjY h01E
      have hB₀W_eq : B₀.1 \ Y = (W.erase x0).erase w0 := eq_of_subset_of_card_le hB₀_subW (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hw0x0, hw0W⟩), card_erase_of_mem hx0W, hW4]; exact hB₀W_ge2)
      have hmiss_c0 : c0 ∉ used c A x0 ∨ c0 ∉ used c A z1 := by
        by_contra! hboth
        have hpz1_1 : (pz z1).card = 1 := by
          by_cases hzw : z1 = w0
          · have hpx_ai : px ∈ ai A z1 := mem_filter.mpr ⟨hpxA, hzw ▸ by simp [hpx_eq]⟩
            have hpx_not : px ∉ pz z1 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hpxc0 ▸ hc0U)
            have hsub : insert px (pz z1) ⊆ ai A z1 := insert_subset hpx_ai fun q hq =>
              mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
            have hle := card_le_card hsub; rw [card_insert_of_notMem hpx_not] at hle
            have := residual_split hA z1; have := (hz_info z1 hz1Z).2.2.1; have := huniq z1 hz1x0
            change _ ≤ ac A z1 at hle; omega
          · have hz1B₀ : z1 ∈ B₀.1 := (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hzw, mem_erase.mpr ⟨hz1x0, hz1W⟩⟩)).1
            have htd2 : 2 ≤ td M z1 := by
              rw [← tc_card hc, ← card_pair hc10]
              exact card_le_card fun k hk => by
                rcases (show k = c1 ∨ k = c0 by simpa using hk) with rfl | rfl
                · exact hc1_tc_z1
                · exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩
            have hbd := d_bound hM z1; have hsp := residual_split hA z1; have hr := (hz_info z1 hz1Z).2.2.1
            have hle := (hz_info z1 hz1Z).2.1; omega
        have hpz0_3 : (pz x0).card = 3 := by omega
        have hsp0 := residual_split hA x0; have hr0 := (hz_info x0 hx0Z).2.2.1; have hle0 := (hz_info x0 hx0Z).2.1
        have hac0_3 : ac A x0 = 3 := by omega
        have hpz0_eq : pz x0 = ai A x0 := eq_of_subset_of_card_le
          (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
          (by change ac A x0 ≤ (pz x0).card; omega)
        rcases mem_union.mp hboth.1 with ht | hp
        · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
          have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
            T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
          exact hx0_not_B₀ (hTB ▸ hx0T)
        · obtain ⟨q, hqA, hx0q, hqc0⟩ := mem_pc.mp hp
          have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩; rw [← hpz0_eq] at hq_ai
          exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
      obtain ⟨hdisjY, h01E⟩ := rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq ⟨c0, hc0U, hmiss_c0⟩
      exact hW_cov_kill_disj B₂ hB₂_er hB₂Y1 hdisjY h01E
    ·
      have hP5 : P.card = 5 := by omega
      have hpz0_3 : (pz x0).card = 3 := by omega
      have hpz1_2 : (pz z1).card = 2 := by omega
      have hsp0 := residual_split hA x0; have hr0 := (hz_info x0 hx0Z).2.2.1; have hle0 := (hz_info x0 hx0Z).2.1
      have hac0_3 : ac A x0 = 3 := by omega
      have hsp1 := residual_split hA z1; have hr1 := (hz_info z1 hz1Z).2.2.1; have hle1 := (hz_info z1 hz1Z).2.1
      have hpd1 := huniq z1 hz1x0; have hac1_2 : ac A z1 = 2 := by omega
      have huz1_3 := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.2; have huc1 := used_card hc hA z1
      have htd1 : td M z1 ≤ 1 := by omega
      have hpz0_eq : pz x0 = ai A x0 := eq_of_subset_of_card_le
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
        (by change ac A x0 ≤ (pz x0).card; omega)
      have hpz1_eq : pz z1 = ai A z1 := eq_of_subset_of_card_le
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
        (by change ac A z1 ≤ (pz z1).card; omega)
      have hc0_not_pc0 : c0 ∉ pc A x0 := fun hp => by
        obtain ⟨q, hqA, hx0q, hqc0⟩ := mem_pc.mp hp
        have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩; rw [← hpz0_eq] at hq_ai
        exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
      have hc0_not_pc1 : c0 ∉ pc A z1 := fun hp => by
        obtain ⟨q, hqA, hz1q, hqc0⟩ := mem_pc.mp hp
        have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← hpz1_eq] at hq_ai
        exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
      have hc0_not_u0 : c0 ∉ used c A x0 := fun hu => by
        rcases mem_union.mp hu with ht | hp
        · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
          have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
            T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
          exact hx0_not_B₀ (hTB ▸ hx0T)
        · exact hc0_not_pc0 hp
      obtain ⟨hdisjY, h01E⟩ := rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq ⟨c0, hc0U, Or.inl hc0_not_u0⟩
      have hc0_u1 : c0 ∈ used c A z1 := (mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ c0)).resolve_left hc0_not_u0
      have hz1B₀ : z1 ∈ B₀.1 := by
        obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ((mem_union.mp hc0_u1).resolve_right hc0_not_pc1)
        have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
          T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
        exact hTB ▸ hz1T
      have hw0x0 : w0 ≠ x0 := fun e => hc0_not_pc0 (mem_pc.mpr ⟨px, hpxA, e ▸ by simp [hpx_eq], hpxc0⟩)
      have hw0z1 : w0 ≠ z1 := fun e => hc0_not_pc1 (mem_pc.mpr ⟨px, hpxA, e ▸ by simp [hpx_eq], hpxc0⟩)
      obtain ⟨j3, hj3F, hj3_3⟩ := hex_j3
      have hj3_not_z1 : j3 ∉ tc c z1 := fun h => by
        have hne : c0 ≠ j3 := fun e => (mem_sdiff.mp hj3F).2 (e ▸ hc0U)
        have htd2 : 2 ≤ td M z1 := by
          rw [← tc_card hc, ← card_pair hne]
          exact card_le_card fun k hk => by
            rcases (show k = c0 ∨ k = j3 by simpa using hk) with rfl | hk2
            · exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩
            · rw [hk2]; exact h
        omega
      obtain ⟨hB₀4, _⟩ := hB₀_quad_of_z1 hz1B₀ ⟨j3, hj3F, hj3_3, hj3_not_z1⟩
      have hB₀Y2 : (B₀.1 ∩ Y).card ≤ 2 := by
        by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 3 2 = 3 by decide] at this; omega
      have hB₀_subW : B₀.1 \ Y ⊆ (W.erase x0).erase w0 := fun v hv => by
        obtain ⟨hvB, hvY⟩ := mem_sdiff.mp hv
        have hvx : v ≠ x := fun e => hxB₀ (e ▸ hvB)
        have hvx0 : v ≠ x0 := fun e => hx0_not_B₀ (e ▸ hvB)
        have hvw0 : v ≠ w0 := fun e => hw0B₀ (e ▸ hvB)
        exact mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩
      have hB₀_sp := card_sdiff_add_card_inter B₀.1 Y
      have hW2_card : ((W.erase x0).erase w0).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hw0x0, hw0W⟩), card_erase_of_mem hx0W, hW4]
      have hB₀Y_eq2 : (B₀.1 ∩ Y).card = 2 := by have := card_le_card hB₀_subW; omega
      have hB₀W_eq : B₀.1 \ Y = (W.erase x0).erase w0 := eq_of_subset_of_card_le hB₀_subW (by omega)
      have hbd := color_cover_Y_bound hA c0 Y (nb E x0 ∩ Y) ∅ inter_subset_right
        (fun y hy => (mem_union.mp ((no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)) ▸ mem_univ c0)).resolve_left hc0_not_u0)
        (fun p hpA hpc0 y hyp hyY v hvp _ hvY => by
          exfalso
          have hvx : v ≠ x := fun e => by
            have hpeq : p = px := by
              by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) hxpx
            rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
          have hvw0 : v ≠ w0 := fun e => by
            have hpeq : p = px := by
              by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) (by simp [hpx_eq])
            rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
          have hvx0 : v ≠ x0 := fun e => hc0_not_u0 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp, hpc0⟩))
          have hvB₀ : v ∈ B₀.1 := (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩)).1
          exact disjoint_left.mp ((hA.1 p hpA).2 B₀ (hB₀_c.trans hpc0.symm)) hvB₀ hvp)
      rw [hcov_c0, inter_comm Y B₀.1, card_empty] at hbd
      change (nb E x0 ∩ Y).card ≤ (B₀.1 ∩ Y).card + 2 * PY.card + 0 at hbd
      have h3x0 := hdegY3 x0 hx0Z
      have hPY1 : 1 ≤ PY.card := by omega
      rw [hB₀Y_eq2, show Nat.choose 2 2 = 1 by decide] at hmass_02
      have hB₂Y1 : (B₂.1 ∩ Y).card ≤ 1 := by
        by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
      exact hW_cov_kill_disj B₂ hB₂_er hB₂Y1 hdisjY h01E
  ·
    have hR10 : R.card = 10 := by omega
    have hm13 : (Triples M).card = 13 := by omega
    have hc1_2 : csz c c1 = 2 := by omega
    have hspd48 : ∑ v : V, pd M v ≤ 48 := by have := sum_pd_le hL hM; omega
    have hq_le1 : (M.filter fun b => b.card = 4).card ≤ 1 := by have := large_quad_budget hL hM; omega
    have hF3_ge2 : 2 ≤ (F.filter fun j => csz c j = 3).card := by
      have hpt (j : I) (_ : j ∈ F) : csz c j ≤ 2 + if csz c j = 3 then 1 else 0 := by
        have := hcsz3 j; split_ifs <;> omega
      have hs := sum_le_sum hpt
      rw [sum_add_distrib, sum_const, smul_eq_mul, hF4, sum_boole, Nat.cast_id] at hs
      omega
    obtain ⟨j3a, hj3a, j3b, hj3b, hj3ab⟩ := one_lt_card.mp (show 1 < (F.filter fun j => csz c j = 3).card by omega)
    have hj3aF := (mem_filter.mp hj3a).1; have hj3a_3 := (mem_filter.mp hj3a).2
    have hj3bF := (mem_filter.mp hj3b).1; have hj3b_3 := (mem_filter.mp hj3b).2
    have hj3_cov (j : I) (hjF : j ∈ F) (hj3 : csz c j = 3) (hx0j : j ∉ tc c x0) (hz1j : j ∉ tc c z1) :
        Y ⊆ cover c j ∧ ∀ p ∈ P, p.2 ≠ j := by
      have hcov9 : 9 ≤ (cover c j).card := by
        have heq : (cover c j).card = ∑ b ∈ cblk c j, b.1.card := by
          simpa only [univ_inter, inter_univ] using cover_inter_card_eq_sum hc j (univ : B)
        rw [heq]
        calc 9 = ∑ _b ∈ cblk c j, 3 := by rw [sum_const, smul_eq_mul, mul_comm]; change 9 = 3 * csz c j; omega
          _ ≤ ∑ b ∈ cblk c j, b.1.card := sum_le_sum fun b _ => (mem_filter.mp b.2).2
      have hsub : cover c j ⊆ Y ∪ ((W.erase x0).erase z1) := fun v hv => by
        by_cases hvY : v ∈ Y
        · exact mem_union_left _ hvY
        · have hvx : v ≠ x := fun e => (mem_sdiff.mp hjF).2 (mem_union_left _ (mem_cover_iff.mp (e ▸ hv)))
          have hvx0 : v ≠ x0 := fun e => hx0j (mem_cover_iff.mp (e ▸ hv))
          have hvz1 : v ≠ z1 := fun e => hz1j (mem_cover_iff.mp (e ▸ hv))
          exact mem_union_right _ (mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩)
      have hdisj : Disjoint Y ((W.erase x0).erase z1) := disjoint_left.mpr fun v hvY hvW =>
        (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hvW).2).2).2 (mem_insert_of_mem hvY)
      have hcard9 : (Y ∪ ((W.erase x0).erase z1)).card = 9 := by
        rw [card_union_of_disjoint hdisj, hY7, card_erase_of_mem (mem_erase.mpr ⟨hz1x0, hz1W⟩),
          card_erase_of_mem hx0W, hW4]
      have heq := eq_of_subset_of_card_le hsub (by omega)
      have hYsub : Y ⊆ cover c j := fun y hy => heq ▸ mem_union_left _ hy
      refine ⟨hYsub, fun p hp hpj => ?_⟩
      obtain ⟨y, hy⟩ := (mem_filter.mp hp).2.2
      obtain ⟨T, hTj, hyT⟩ := mem_biUnion.mp (hYsub (mem_inter.mp hy).2)
      exact disjoint_left.mp ((hA.1 p (mem_filter.mp hp).1).2 T ((mem_filter.mp hTj).2.trans hpj.symm)) hyT (mem_inter.mp hy).1
    have hz1B₀_forces (hz1B₀ : z1 ∈ B₀.1) : B₀.1.card = 4 ∧ td M z1 = 1 := by
      have htdz1_le2 : td M z1 ≤ 2 := by
        have := d_bound hM z1; have := residual_split hA z1; have := (hz_info z1 hz1Z).2.2.1; have := (hz_info z1 hz1Z).2.1; omega
      have hex_j : ∃ j ∈ F, csz c j = 3 ∧ j ∉ tc c z1 := by
        by_contra! hall
        have ha : j3a ∈ tc c z1 := hall j3a hj3aF hj3a_3
        have hb : j3b ∈ tc c z1 := hall j3b hj3bF hj3b_3
        have hc0_in : c0 ∈ tc c z1 := mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩
        have hne1 : c0 ≠ j3a := fun e => (mem_sdiff.mp hj3aF).2 (e ▸ hc0U)
        have hne2 : c0 ≠ j3b := fun e => (mem_sdiff.mp hj3bF).2 (e ▸ hc0U)
        have h3 : 3 ≤ td M z1 := by
          rw [← tc_card hc]
          have hsub : ({c0, j3a, j3b} : Finset I) ⊆ tc c z1 := fun k hk => by
            rcases (show k = c0 ∨ k = j3a ∨ k = j3b by simpa using hk) with rfl | rfl | rfl <;> assumption
          have hle := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hj3ab] at hle; exact hle
        omega
      exact hB₀_quad_of_z1 hz1B₀ hex_j
    let Ssub : B := {x, x0, z1}
    let Pdisj := (Pairs M).filter fun e => Disjoint e Ssub
    have hsum_Ssub : ∑ v ∈ Ssub, pd M v = 8 + 9 + (rdeg M A z1 + ac A z1) := by
      rw [show Ssub = {x, x0, z1} from rfl, sum_insert (by simp [hxx0, hxz1]),
        sum_insert (by simp [hz1x0.symm]), sum_singleton]
      have := residual_split hA z1; omega
    have hcov1Y : Y ∩ cover c c1 = B₂.1 ∩ Y := by
      ext v; simp only [mem_inter, cover, mem_biUnion]
      constructor
      · rintro ⟨hvY, T, hT, hvT⟩
        have hTne : T ≠ B₁ := fun e => by
          subst e; exact lin_disj_pair_triple hL hM (fun (e2 : x = v) => hxY (e2.symm ▸ hvY)) hxB₁ hvT (mem_sdiff.mp (mem_nb.mp hvY)).1
        have hTeq : T = B₂ := Finset.card_le_one.mp (show ((cblk c c1).erase B₁).card ≤ 1 by
          change (cblk c c1).card = 2 at hc1_2; rw [card_erase_of_mem hB₁_mem, hc1_2])
          T (mem_erase.mpr ⟨hTne, hT⟩) B₂ hB₂_er
        exact ⟨hTeq ▸ hvT, hvY⟩
      · rintro ⟨hvB, hvY⟩; exact ⟨hvY, B₂, hB₂_mem, hvB⟩
    have hPdisj_bound {k : ℕ} (hk : ((Pairs M).filter fun e => e ⊆ Ssub).card ≤ k) :
        ac A z1 + Pdisj.card ≤ 1 + k := by
      have hid := sum_pd_subset_le M Ssub hk
      change 2 * (∑ v ∈ Ssub, pd M v) + 2 * Pdisj.card ≤ (∑ v : V, pd M v) + 2 * k at hid
      have hr1 := (hz_info z1 hz1Z).2.2.1; omega
    have hP_Ssub_le_of_w0 (hw0_out : w0 ≠ x0 ∧ w0 ≠ z1) :
        ((Pairs M).filter fun e => e ⊆ Ssub).card ≤ 1 := by
      have hsub : ((Pairs M).filter fun e => e ⊆ Ssub) ⊆ {{x0, z1}} := fun e he => by
        obtain ⟨hePairs, heS⟩ := mem_filter.mp he
        have hxne : x ∉ e := fun hxe => by
          obtain ⟨w, hwx, hew⟩ := ends (pair2 hePairs) hxe
          have hwS : w ∈ Ssub := heS (by simp [hew])
          have hnotE : e ∉ E := fun hE => by
            have hwY : w ∈ Y := mem_nb.mpr (hew ▸ hE)
            rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using hwS) with rfl | rfl | rfl
            · exact hwx rfl
            · exact hx0Y hwY
            · exact (mem_sdiff.mp hz1W).2 (mem_insert_of_mem hwY)
          have hA_in : e ∈ A.image Prod.fst := by by_contra h; exact hnotE (mem_sdiff.mpr ⟨hePairs, h⟩)
          obtain ⟨q, hqA, hqe⟩ := mem_image.mp hA_in
          have hqeq : q = px := Finset.card_le_one.mp (show (ai A x).card ≤ 1 by change ac A x ≤ 1; omega)
            q (mem_filter.mpr ⟨hqA, hqe ▸ hxe⟩) px (mem_filter.mpr ⟨hpxA, hxpx⟩)
          have hw_in : w ∈ ({x, w0} : B) := hpx_eq ▸ hqeq ▸ hqe ▸ by simp [hew]
          have hww0 : w = w0 := (show w = x ∨ w = w0 by simpa using hw_in).resolve_left hwx
          rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using hwS) with rfl | rfl | rfl
          · exact hwx rfl
          · exact hw0_out.1 hww0.symm
          · exact hw0_out.2 hww0.symm
        have hsub01 : e ⊆ ({x0, z1} : B) := fun w hw => by
          rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using heS hw) with rfl | rfl | rfl
          · exact (hxne hw).elim
          · simp
          · simp
        exact mem_singleton.mpr (eq_of_subset_of_card_le hsub01 (by rw [pair2 hePairs, card_pair hz1x0.symm]))
      exact (card_le_card hsub).trans (card_singleton _).le
    rcases (show P.card = 5 ∨ P.card = 4 ∨ P.card = 3 by omega) with hP5 | hP4 | hP3
    ·
      have hpz0_3 : (pz x0).card = 3 := by omega
      have hpz1_2 : (pz z1).card = 2 := by omega
      have hsp0 := residual_split hA x0; have hr0 := (hz_info x0 hx0Z).2.2.1; have hle0 := (hz_info x0 hx0Z).2.1
      have hac0_3 : ac A x0 = 3 := by omega
      have hsp1 := residual_split hA z1; have hr1 := (hz_info z1 hz1Z).2.2.1; have hle1 := (hz_info z1 hz1Z).2.1
      have hpd1 := huniq z1 hz1x0; have hac1_2 : ac A z1 = 2 := by omega
      have hpz0_eq : pz x0 = ai A x0 := eq_of_subset_of_card_le
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
        (by change ac A x0 ≤ (pz x0).card; omega)
      have hpz1_eq : pz z1 = ai A z1 := eq_of_subset_of_card_le
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
        (by change ac A z1 ≤ (pz z1).card; omega)
      have hnot_pcU (v : V) (hv : v = x0 ∨ v = z1) (u : I) (huU : u ∈ U) : u ∉ pc A v := fun hp => by
        obtain ⟨q, hqA, hvq, hqu⟩ := mem_pc.mp hp
        rcases hv with hv0 | hv1
        · have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hv0 ▸ hvq⟩; rw [← hpz0_eq] at hq_ai
          exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqu ▸ huU)
        · have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hv1 ▸ hvq⟩; rw [← hpz1_eq] at hq_ai
          exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqu ▸ huU)
      have hw0_out : w0 ≠ x0 ∧ w0 ≠ z1 :=
        ⟨fun e => hnot_pcU x0 (Or.inl rfl) c0 hc0U (mem_pc.mpr ⟨px, hpxA, e ▸ by simp [hpx_eq], hpxc0⟩),
         fun e => hnot_pcU z1 (Or.inr rfl) c0 hc0U (mem_pc.mpr ⟨px, hpxA, e ▸ by simp [hpx_eq], hpxc0⟩)⟩
      have hPdisj0 : Pdisj.card = 0 := by have := hPdisj_bound (hP_Ssub_le_of_w0 hw0_out); omega
      have hc0_not_u0 : c0 ∉ used c A x0 := fun hu => by
        rcases mem_union.mp hu with ht | hp
        · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
          have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
            T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
          exact hx0_not_B₀ (hTB ▸ hx0T)
        · exact hnot_pcU x0 (Or.inl rfl) c0 hc0U hp
      obtain ⟨_, h01E⟩ := rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq ⟨c0, hc0U, Or.inl hc0_not_u0⟩
      have hc0_u1 : c0 ∈ used c A z1 := (mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ c0)).resolve_left hc0_not_u0
      have hz1B₀ : z1 ∈ B₀.1 := by
        obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ((mem_union.mp hc0_u1).resolve_right (hnot_pcU z1 (Or.inr rfl) c0 hc0U))
        have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
          T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
        exact hTB ▸ hz1T
      obtain ⟨_, htd1_eq⟩ := hz1B₀_forces hz1B₀
      have hc1_not_u1 : c1 ∉ used c A z1 := fun hu => by
        rcases mem_union.mp hu with ht | hp
        · have htd2 : 2 ≤ td M z1 := by
            rw [← tc_card hc, ← card_pair hc10]
            exact card_le_card fun k hk => by
              rcases (show k = c1 ∨ k = c0 by simpa using hk) with rfl | rfl; exact ht; exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩
          omega
        · exact hnot_pcU z1 (Or.inr rfl) c1 hc1U hp
      have hB₀Y3 : 3 ≤ (B₀.1 ∩ Y).card := by
        have hsub : nb E x0 ∩ Y ⊆ B₀.1 ∩ Y := fun y hy => by
          obtain ⟨hy0, hyY⟩ := mem_inter.mp hy
          have hu : c0 ∈ used c A y := (mem_union.mp ((no_add hA hmin (mem_nb.mp hy0)) ▸ mem_univ c0)).resolve_left hc0_not_u0
          rcases mem_union.mp hu with ht | hp
          · exact mem_inter.mpr ⟨hcov_c0 ▸ mem_cover_iff.mpr ht, hyY⟩
          · obtain ⟨p, hpA, hyp, hpc0⟩ := mem_pc.mp hp
            have hdisj : Disjoint p.1 Ssub := disjoint_left.mpr fun v hvp hvS => by
              rcases (show v = x ∨ v = x0 ∨ v = z1 by simpa [Ssub] using hvS) with hvx | hvx0 | hvz1
              · have hpeq : p = px := by
                  by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (hvx ▸ hvp) hxpx
                rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
              · exact hnot_pcU x0 (Or.inl rfl) c0 hc0U (mem_pc.mpr ⟨p, hpA, hvx0 ▸ hvp, hpc0⟩)
              · exact hnot_pcU z1 (Or.inr rfl) c0 hc0U (mem_pc.mpr ⟨p, hpA, hvz1 ▸ hvp, hpc0⟩)
            exact (notMem_empty p.1 (card_eq_zero.mp hPdisj0 ▸ mem_filter.mpr ⟨(hA.1 p hpA).1, hdisj⟩)).elim
        exact (hdegY3 x0 hx0Z).trans (card_le_card hsub)
      have hB₂Y3 : 3 ≤ (B₂.1 ∩ Y).card := by
        have hsub : nb E z1 ∩ Y ⊆ B₂.1 ∩ Y := fun y hy => by
          obtain ⟨hy1, hyY⟩ := mem_inter.mp hy
          have hu : c1 ∈ used c A y := (mem_union.mp ((no_add hA hmin (mem_nb.mp hy1)) ▸ mem_univ c1)).resolve_left hc1_not_u1
          rcases mem_union.mp hu with ht | hp
          · exact hcov1Y ▸ mem_inter.mpr ⟨hyY, mem_cover_iff.mpr ht⟩
          · obtain ⟨p, hpA, _, hpc1⟩ := mem_pc.mp hp
            have hdisj : Disjoint p.1 Ssub := disjoint_left.mpr fun v hvp hvS => by
              rcases (show v = x ∨ v = x0 ∨ v = z1 by simpa [Ssub] using hvS) with hvx | hvx0 | hvz1
              · exact disjoint_left.mp ((hA.1 p hpA).2 B₁ (hB₁c.trans hpc1.symm)) hxB₁ (hvx ▸ hvp)
              · exact hnot_pcU x0 (Or.inl rfl) c1 hc1U (mem_pc.mpr ⟨p, hpA, hvx0 ▸ hvp, hpc1⟩)
              · exact hnot_pcU z1 (Or.inr rfl) c1 hc1U (mem_pc.mpr ⟨p, hpA, hvz1 ▸ hvp, hpc1⟩)
            exact (notMem_empty p.1 (card_eq_zero.mp hPdisj0 ▸ mem_filter.mpr ⟨(hA.1 p hpA).1, hdisj⟩)).elim
        exact (hdegY3 z1 hz1Z).trans (card_le_card hsub)
      have hc0_ch : 3 ≤ (B₀.1 ∩ Y).card.choose 2 := by
        have := Nat.choose_le_choose 2 hB₀Y3; exact (show 3 = Nat.choose 3 2 by decide) ▸ this
      have hc2_ch : 3 ≤ (B₂.1 ∩ Y).card.choose 2 := by
        have := Nat.choose_le_choose 2 hB₂Y3; exact (show 3 = Nat.choose 3 2 by decide) ▸ this
      omega
    ·
      have hac0_le3 : ac A x0 ≤ 3 := by have := residual_split hA x0; have := (hz_info x0 hx0Z).2.2.1; omega
      have hac1_le2 : ac A z1 ≤ 2 := by have := residual_split hA z1; have := (hz_info z1 hz1Z).2.2.1; have := huniq z1 hz1x0; omega
      have h01E_extra_pair (j : I) (hjF : j ∈ F) (hj3 : csz c j = 3)
          (hx0j : j ∉ tc c x0) (hz1j : j ∉ tc c z1) (h01E : ({x0, z1} : B) ∈ E) :
          ∃ q ∈ A, q.2 = j ∧ (x0 ∈ q.1 ∨ z1 ∈ q.1) ∧ q ∉ P := by
        have hj_not_P := (hj3_cov j hjF hj3 hx0j hz1j).2
        have hj_in : j ∈ used c A x0 ∨ j ∈ used c A z1 := mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ j)
        rcases hj_in with h0 | h1
        · obtain ⟨q, hqA, hx0q, hqj⟩ := mem_pc.mp ((mem_union.mp h0).resolve_left hx0j)
          exact ⟨q, hqA, hqj, Or.inl hx0q, fun hqP => hj_not_P q hqP hqj⟩
        · obtain ⟨q, hqA, hz1q, hqj⟩ := mem_pc.mp ((mem_union.mp h1).resolve_left hz1j)
          exact ⟨q, hqA, hqj, Or.inr hz1q, fun hqP => hj_not_P q hqP hqj⟩
      have h01E : ({x0, z1} : B) ∈ E := by
        by_contra hnotE
        have hbothU : U ⊆ used c A x0 ∧ U ⊆ used c A z1 := by
          constructor <;> intro u huU <;> by_contra hnot
          · exact hnotE (rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq ⟨u, huU, Or.inl hnot⟩).2
          · exact hnotE (rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq ⟨u, huU, Or.inr hnot⟩).2
        have hz1F1 : (used c A z1 ∩ F).card ≤ 1 := by
          have hsp := card_sdiff_add_card_inter (used c A z1) U
          have h1 : used c A z1 \ U = used c A z1 ∩ F := by ext i; simp [U, F]
          have huz3 := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.2
          rw [h1, inter_eq_right.mpr hbothU.2, hux2] at hsp; omega
        have hpz1_le1 : (pz z1).card ≤ 1 := by
          have hle : (pz z1).card ≤ (used c A z1 ∩ F).card := by
            refine card_le_card_of_injOn Prod.snd ?_ ?_
            · intro p hp; have h1 := (mem_filter.mp (mem_coe.mp hp)).1; have h2 := (mem_filter.mp (mem_coe.mp hp)).2
              exact mem_coe.mpr (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp h1).1, h2, rfl⟩), (mem_filter.mp h1).2.1⟩)
            · intro p1 h1 p2 h2 heq; by_contra hne
              have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
              exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp h1').1).1 p2 (mem_filter.mp (mem_filter.mp h2').1).1 hne).2 heq)
                (mem_filter.mp h1').2 (mem_filter.mp h2').2
          omega
        have hc0_pc0 : c0 ∈ pc A x0 := (mem_union.mp (hbothU.1 hc0U)).resolve_left (fun ht => by
          obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
          have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
            T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
          exact hx0_not_B₀ (hTB ▸ hx0T))
        obtain ⟨q0, hq0A, hx0q0, hq0c0⟩ := mem_pc.mp hc0_pc0
        have hq0_not : q0 ∉ pz x0 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hq0c0 ▸ hc0U)
        have hsub : insert q0 (pz x0) ⊆ ai A x0 := insert_subset (mem_filter.mpr ⟨hq0A, hx0q0⟩) fun q hq =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        have hle := card_le_card hsub; rw [card_insert_of_notMem hq0_not] at hle
        change _ ≤ ac A x0 at hle; omega
      by_cases hex_miss : (j3a ∉ tc c x0 ∧ j3a ∉ tc c z1) ∨ (j3b ∉ tc c x0 ∧ j3b ∉ tc c z1)
      ·
        have hj_get : ∃ j ∈ F, csz c j = 3 ∧ j ∉ tc c x0 ∧ j ∉ tc c z1 := by
          rcases hex_miss with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact ⟨j3a, hj3aF, hj3a_3, h0, h1⟩
          · exact ⟨j3b, hj3bF, hj3b_3, h0, h1⟩
        obtain ⟨j, hjF, hj3, hx0j, hz1j⟩ := hj_get
        obtain ⟨q, hqA, hqj, hq01, hqNotP⟩ := h01E_extra_pair j hjF hj3 hx0j hz1j h01E
        have hdisj_pz : Disjoint (pz x0) (pz z1) := disjoint_left.mpr fun p h0 h1 => by
          obtain ⟨y, hy, w, hwW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp h0).1
          have hx0e : x0 ∈ ({y, w} : B) := he ▸ (mem_filter.mp h0).2
          have hz1e : z1 ∈ ({y, w} : B) := he ▸ (mem_filter.mp h1).2
          have h1' : x0 = w := (show x0 = y ∨ x0 = w by simpa using hx0e).resolve_left (fun e => hx0Y (e ▸ hy))
          have h2' : z1 = w := (show z1 = y ∨ z1 = w by simpa using hz1e).resolve_left (fun e => (mem_sdiff.mp hz1W).2 (mem_insert_of_mem (e ▸ hy)))
          exact hz1x0 (h2'.trans h1'.symm)
        have hP_eq_un : P = pz x0 ∪ pz z1 := (eq_of_subset_of_card_le
          (union_subset (filter_subset (fun p => x0 ∈ p.1) P) (filter_subset (fun p => z1 ∈ p.1) P))
          (by rw [card_union_of_disjoint hdisj_pz, hpz_sum])).symm
        have hdisj_ai : Disjoint (ai A x0) (ai A z1) := disjoint_left.mpr fun p h0 h1 => by
          have hp0 := (mem_filter.mp h0).2; have hp1 := (mem_filter.mp h1).2
          have hpeq : p.1 = {x0, z1} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = x0 ∨ v = z1 by simpa using hv) with rfl | rfl <;> assumption)
            (by rw [card_pair hz1x0.symm, pair2 (hA.1 p (mem_filter.mp h0).1).1])).symm
          exact (mem_sdiff.mp h01E).2 (mem_image.mpr ⟨p, (mem_filter.mp h0).1, hpeq⟩)
        have hsub_ai : insert q P ⊆ ai A x0 ∪ ai A z1 := by
          intro p hp; rcases mem_insert.mp hp with rfl | hpP
          · rcases hq01 with h0 | h1
            · exact mem_union_left _ (mem_filter.mpr ⟨hqA, h0⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hqA, h1⟩)
          · rw [hP_eq_un] at hpP; rcases mem_union.mp hpP with h0 | h1
            · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h0).1).1, (mem_filter.mp h0).2⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2⟩)
        have hcard_ai : (ai A x0 ∪ ai A z1).card = ac A x0 + ac A z1 := card_union_of_disjoint hdisj_ai
        have hle5 := card_le_card hsub_ai
        rw [card_insert_of_notMem hqNotP, hcard_ai, hP4] at hle5
        have heq_ai : insert q P = ai A x0 ∪ ai A z1 := eq_of_subset_of_card_le hsub_ai (by rw [card_insert_of_notMem hqNotP, hcard_ai, hP4]; omega)
        have hU_not_pc (u : I) (huU : u ∈ U) : u ∉ pc A x0 ∧ u ∉ pc A z1 := by
          constructor <;> intro hp <;> obtain ⟨p, hpA, hvp, hpu⟩ := mem_pc.mp hp
          · have hp_in : p ∈ insert q P := heq_ai ▸ mem_union_left _ (mem_filter.mpr ⟨hpA, hvp⟩)
            rcases mem_insert.mp hp_in with rfl | hpP
            · exact (mem_sdiff.mp hjF).2 (hqj ▸ hpu ▸ huU)
            · exact (mem_sdiff.mp (mem_filter.mp hpP).2.1).2 (hpu ▸ huU)
          · have hp_in : p ∈ insert q P := heq_ai ▸ mem_union_right _ (mem_filter.mpr ⟨hpA, hvp⟩)
            rcases mem_insert.mp hp_in with rfl | hpP
            · exact (mem_sdiff.mp hjF).2 (hqj ▸ hpu ▸ huU)
            · exact (mem_sdiff.mp (mem_filter.mp hpP).2.1).2 (hpu ▸ huU)
        have hc0_in : c0 ∈ used c A x0 ∨ c0 ∈ used c A z1 := mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ c0)
        have hz1B₀ : z1 ∈ B₀.1 := by
          rcases hc0_in with h0 | h1
          · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ((mem_union.mp h0).resolve_right (hU_not_pc c0 hc0U).1)
            have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
              T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
            exact (hx0_not_B₀ (hTB ▸ hx0T)).elim
          · obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ((mem_union.mp h1).resolve_right (hU_not_pc c0 hc0U).2)
            have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
              T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
            exact hTB ▸ hz1T
        obtain ⟨_, htd1_eq⟩ := hz1B₀_forces hz1B₀
        have hc1_not_tc1 : c1 ∉ tc c z1 := fun ht => by
          have htd2 : 2 ≤ td M z1 := by
            rw [← tc_card hc, ← card_pair hc10]
            exact card_le_card fun k hk => by
              rcases (show k = c1 ∨ k = c0 by simpa using hk) with rfl | rfl; exact ht; exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩
          omega
        have hc1_tc0 : c1 ∈ tc c x0 := by
          have h1 : c1 ∈ used c A x0 ∨ c1 ∈ used c A z1 := mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ c1)
          exact (mem_union.mp (h1.resolve_right (fun h => (mem_union.mp h).elim hc1_not_tc1 (hU_not_pc c1 hc1U).2))).resolve_right (hU_not_pc c1 hc1U).1
        have hmiss_both (j' : I) (hj'F : j' ∈ F) : j' ∉ tc c x0 ∧ j' ∉ tc c z1 := by
          constructor <;> intro ht
          · have hne : c1 ≠ j' := fun e => (mem_sdiff.mp hj'F).2 (e ▸ hc1U)
            have htd2 : 2 ≤ td M x0 := by
              rw [← tc_card hc, ← card_pair hne]
              exact card_le_card fun k hk => by
                rcases (show k = c1 ∨ k = j' by simpa using hk) with rfl | hk2; exact hc1_tc0; rw [hk2]; exact ht
            omega
          · have hne : c0 ≠ j' := fun e => (mem_sdiff.mp hj'F).2 (e ▸ hc0U)
            have htd2 : 2 ≤ td M z1 := by
              rw [← tc_card hc, ← card_pair hne]
              exact card_le_card fun k hk => by
                rcases (show k = c0 ∨ k = j' by simpa using hk) with rfl | hk2; exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩; rw [hk2]; exact ht
            omega
        obtain ⟨qa, hqaA, hqaj, hqa01, hqaNotP⟩ := h01E_extra_pair j3a hj3aF hj3a_3 (hmiss_both j3a hj3aF).1 (hmiss_both j3a hj3aF).2 h01E
        obtain ⟨qb, hqbA, hqbj, hqb01, hqbNotP⟩ := h01E_extra_pair j3b hj3bF hj3b_3 (hmiss_both j3b hj3bF).1 (hmiss_both j3b hj3bF).2 h01E
        have hqa_in : qa ∈ insert q P := heq_ai ▸ (hqa01.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hqaA, h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hqaA, h⟩)))
        have hqb_in : qb ∈ insert q P := heq_ai ▸ (hqb01.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hqbA, h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hqbA, h⟩)))
        have hqa_eq : qa = q := (mem_insert.mp hqa_in).resolve_right hqaNotP
        have hqb_eq : qb = q := (mem_insert.mp hqb_in).resolve_right hqbNotP
        exact hj3ab (hqaj.symm.trans ((congrArg Prod.snd (hqa_eq.trans hqb_eq.symm)).trans hqbj))
      ·
        push Not at hex_miss
        have htdz1_le2 : td M z1 ≤ 2 := by
          have := d_bound hM z1; have := residual_split hA z1; have := (hz_info z1 hz1Z).2.2.1; have := (hz_info z1 hz1Z).2.1; omega
        by_cases hc1_not_both : c1 ∉ tc c x0 ∧ c1 ∉ tc c z1
        ·
          have hdisj12 : Disjoint B₂.1 B₁.1 := disjoint_left.mpr fun v hv2 hv1 =>
            hc B₂ B₁ (mem_erase.mp hB₂_er).1 ⟨v, mem_inter.mpr ⟨hv2, hv1⟩⟩ (hB₂c.trans hB₁c.symm)
          have hB₁_sub2 : B₁.1.erase x ⊆ (W.erase x0).erase z1 := fun w hw => by
            have hwW := hB₁_sub hw
            have hwx0 : w ≠ x0 := fun e => hc1_not_both.1 (mem_tc.mpr ⟨B₁, e ▸ (mem_erase.mp hw).2, hB₁c⟩)
            have hwz1 : w ≠ z1 := fun e => hc1_not_both.2 (mem_tc.mpr ⟨B₁, e ▸ (mem_erase.mp hw).2, hB₁c⟩)
            exact mem_erase.mpr ⟨hwz1, mem_erase.mpr ⟨hwx0, hwW⟩⟩
          have hB₁_eq2 : B₁.1.erase x = (W.erase x0).erase z1 := eq_of_subset_of_card_le hB₁_sub2 (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hz1x0, hz1W⟩), card_erase_of_mem hx0W, hW4]; exact hB₁_ge2)
          have hB₂_subY : B₂.1 ⊆ Y := fun v hv => by
            by_contra hvY
            have hvx : v ≠ x := fun e => disjoint_left.mp hdisj12 hv (e ▸ hxB₁)
            have hvx0 : v ≠ x0 := fun e => hc1_not_both.1 (mem_tc.mpr ⟨B₂, e ▸ hv, hB₂c⟩)
            have hvz1 : v ≠ z1 := fun e => hc1_not_both.2 (mem_tc.mpr ⟨B₂, e ▸ hv, hB₂c⟩)
            have hvW2 : v ∈ (W.erase x0).erase z1 := mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩
            exact disjoint_left.mp hdisj12 hv (mem_erase.mp (hB₁_eq2.symm ▸ hvW2)).2
          have hB₂Y3 : 3 ≤ (B₂.1 ∩ Y).card := by
            rw [inter_eq_left.mpr hB₂_subY]; exact (mem_filter.mp B₂.2).2
          have hc2_ch : 3 ≤ (B₂.1 ∩ Y).card.choose 2 := by
            have := Nat.choose_le_choose 2 hB₂Y3; exact (show 3 = Nat.choose 3 2 by decide) ▸ this
          have hPY0 : PY.card = 0 := by omega
          have hB₀Y1 : (B₀.1 ∩ Y).card ≤ 1 := by
            by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
          have hz1_not_B₀ : z1 ∉ B₀.1 := fun hz1B₀ => by
            obtain ⟨hB₀4, htd1_eq⟩ := hz1B₀_forces hz1B₀
            have ha_not : j3a ∉ tc c z1 := fun h => by
              have hne : c0 ≠ j3a := fun e => (mem_sdiff.mp hj3aF).2 (e ▸ hc0U)
              have htd2 : 2 ≤ td M z1 := by
                rw [← tc_card hc, ← card_pair hne]
                exact card_le_card fun k hk => by
                  rcases (show k = c0 ∨ k = j3a by simpa using hk) with rfl | hk2; exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩; rw [hk2]; exact h
              omega
            have hb_not : j3b ∉ tc c z1 := fun h => by
              have hne : c0 ≠ j3b := fun e => (mem_sdiff.mp hj3bF).2 (e ▸ hc0U)
              have htd2 : 2 ≤ td M z1 := by
                rw [← tc_card hc, ← card_pair hne]
                exact card_le_card fun k hk => by
                  rcases (show k = c0 ∨ k = j3b by simpa using hk) with rfl | hk2; exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩; rw [hk2]; exact h
              omega
            have ha0 : j3a ∈ tc c x0 := by by_contra h; exact ha_not (hex_miss.1 h)
            have hb0 : j3b ∈ tc c x0 := by by_contra h; exact hb_not (hex_miss.2 h)
            have htd2 : 2 ≤ td M x0 := by
              rw [← tc_card hc, ← card_pair hj3ab]
              exact card_le_card fun k hk => by rcases (show k = j3a ∨ k = j3b by simpa using hk) with rfl | rfl <;> assumption
            omega
          have hB₀_sub2 : B₀.1 \ Y ⊆ (W.erase x0).erase z1 := fun v hv => by
            obtain ⟨hvB, hvY⟩ := mem_sdiff.mp hv
            have hvx : v ≠ x := fun e => hxB₀ (e ▸ hvB)
            have hvx0 : v ≠ x0 := fun e => hx0_not_B₀ (e ▸ hvB)
            have hvz1 : v ≠ z1 := fun e => hz1_not_B₀ (e ▸ hvB)
            exact mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩
          have hB₀W_ge2 : 2 ≤ (B₀.1 \ Y).card := by
            have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2
            have hsp := card_sdiff_add_card_inter B₀.1 Y; omega
          have hB₀W_eq : B₀.1 \ Y = (W.erase x0).erase z1 := eq_of_subset_of_card_le hB₀_sub2 (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hz1x0, hz1W⟩), card_erase_of_mem hx0W, hW4]; exact hB₀W_ge2)
          have hw0_in : w0 = x0 ∨ w0 = z1 := by
            by_contra! hne
            exact hw0B₀ (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hne.2, mem_erase.mpr ⟨hne.1, hw0W⟩⟩)).1
          rcases hw0_in with hw0x0 | hw0z1
          · have hpz0_le2 : (pz x0).card ≤ 2 := by
              have hpx_not : px ∉ pz x0 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hpxc0 ▸ hc0U)
              have hsub : insert px (pz x0) ⊆ ai A x0 := insert_subset (mem_filter.mpr ⟨hpxA, hw0x0 ▸ by simp [hpx_eq]⟩) fun q hq =>
                mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
              have hle := card_le_card hsub; rw [card_insert_of_notMem hpx_not] at hle; change _ ≤ ac A x0 at hle; omega
            have hpz1_2 : (pz z1).card = 2 := by omega
            have hpz1_eq : pz z1 = ai A z1 := eq_of_subset_of_card_le
              (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
              (by change ac A z1 ≤ (pz z1).card; omega)
            have hc0_not_u1 : c0 ∉ used c A z1 := fun hu => by
              rcases mem_union.mp hu with ht | hp
              · obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ht
                have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
                  T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
                exact hz1_not_B₀ (hTB ▸ hz1T)
              · obtain ⟨q, hqA, hz1q, hqc0⟩ := mem_pc.mp hp
                have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← hpz1_eq] at hq_ai
                exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
            have hbd := color_cover_Y_bound hA c0 Y (nb E z1 ∩ Y) ∅ inter_subset_right
              (fun y hy => (mem_union.mp ((no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)) ▸ mem_univ c0)).resolve_left hc0_not_u1)
              (fun p hpA hpc0 y hyp hyY v hvp _ hvY => by
                exfalso
                have hvx : v ≠ x := fun e => by
                  have hpeq : p = px := by
                    by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) hxpx
                  rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
                have hvx0 : v ≠ x0 := fun e => by
                  have hpeq : p = px := by
                    by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) (hw0x0 ▸ by simp [hpx_eq])
                  rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
                have hvz1 : v ≠ z1 := fun e => hc0_not_u1 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp, hpc0⟩))
                have hvB₀ : v ∈ B₀.1 := (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩)).1
                exact disjoint_left.mp ((hA.1 p hpA).2 B₀ (hB₀_c.trans hpc0.symm)) hvB₀ hvp)
            rw [hcov_c0, inter_comm Y B₀.1, card_empty] at hbd
            change (nb E z1 ∩ Y).card ≤ (B₀.1 ∩ Y).card + 2 * PY.card + 0 at hbd
            have := hdegY3 z1 hz1Z; omega
          · have hpz1_1 : (pz z1).card = 1 := by
              have hpx_not : px ∉ pz z1 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hpxc0 ▸ hc0U)
              have hsub : insert px (pz z1) ⊆ ai A z1 := insert_subset (mem_filter.mpr ⟨hpxA, hw0z1 ▸ by simp [hpx_eq]⟩) fun q hq =>
                mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
              have hle := card_le_card hsub; rw [card_insert_of_notMem hpx_not] at hle; change _ ≤ ac A z1 at hle; omega
            have hpz0_3 : (pz x0).card = 3 := by omega
            have hpz0_eq : pz x0 = ai A x0 := eq_of_subset_of_card_le
              (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
              (by change ac A x0 ≤ (pz x0).card; omega)
            have hc0_not_u0 : c0 ∉ used c A x0 := fun hu => by
              rcases mem_union.mp hu with ht | hp
              · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
                have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
                  T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
                exact hx0_not_B₀ (hTB ▸ hx0T)
              · obtain ⟨q, hqA, hx0q, hqc0⟩ := mem_pc.mp hp
                have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩; rw [← hpz0_eq] at hq_ai
                exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
            have hbd := color_cover_Y_bound hA c0 Y (nb E x0 ∩ Y) ∅ inter_subset_right
              (fun y hy => (mem_union.mp ((no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)) ▸ mem_univ c0)).resolve_left hc0_not_u0)
              (fun p hpA hpc0 y hyp hyY v hvp _ hvY => by
                exfalso
                have hvx : v ≠ x := fun e => by
                  have hpeq : p = px := by
                    by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) hxpx
                  rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
                have hvz1 : v ≠ z1 := fun e => by
                  have hpeq : p = px := by
                    by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) (hw0z1 ▸ by simp [hpx_eq])
                  rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
                have hvx0 : v ≠ x0 := fun e => hc0_not_u0 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp, hpc0⟩))
                have hvB₀ : v ∈ B₀.1 := (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩)).1
                exact disjoint_left.mp ((hA.1 p hpA).2 B₀ (hB₀_c.trans hpc0.symm)) hvB₀ hvp)
            rw [hcov_c0, inter_comm Y B₀.1, card_empty] at hbd
            change (nb E x0 ∩ Y).card ≤ (B₀.1 ∩ Y).card + 2 * PY.card + 0 at hbd
            have := hdegY3 x0 hx0Z; omega
        ·
          have hcase : j3a ∈ tc c z1 ∧ j3b ∈ tc c z1 := by
            by_cases hc1_x0 : c1 ∈ tc c x0
            · have hmiss0 (j' : I) (hj'F : j' ∈ F) : j' ∉ tc c x0 := fun ht => by
                have hne : c1 ≠ j' := fun e => (mem_sdiff.mp hj'F).2 (e ▸ hc1U)
                have htd2 : 2 ≤ td M x0 := by
                  rw [← tc_card hc, ← card_pair hne]
                  exact card_le_card fun k hk => by
                    rcases (show k = c1 ∨ k = j' by simpa using hk) with rfl | hk2; exact hc1_x0; rw [hk2]; exact ht
                omega
              exact ⟨hex_miss.1 (hmiss0 j3a hj3aF), hex_miss.2 (hmiss0 j3b hj3bF)⟩
            · have hc1_z1 : c1 ∈ tc c z1 := by by_contra h; exact hc1_not_both ⟨hc1_x0, h⟩
              exfalso
              have htd2_z1 : 2 ≤ td M z1 := by
                have hja_or_jb : j3a ∈ tc c z1 ∨ j3b ∈ tc c z1 := by
                  by_contra! hneither
                  have ha0 : j3a ∈ tc c x0 := by by_contra h; exact hneither.1 (hex_miss.1 h)
                  have hb0 : j3b ∈ tc c x0 := by by_contra h; exact hneither.2 (hex_miss.2 h)
                  have htd2 : 2 ≤ td M x0 := by
                    rw [← tc_card hc, ← card_pair hj3ab]
                    exact card_le_card fun k hk => by rcases (show k = j3a ∨ k = j3b by simpa using hk) with rfl | rfl <;> assumption
                  omega
                rcases hja_or_jb with ha | hb
                · have hne : c1 ≠ j3a := fun e => (mem_sdiff.mp hj3aF).2 (e ▸ hc1U)
                  rw [← tc_card hc, ← card_pair hne]
                  exact card_le_card fun k hk => by rcases (show k = c1 ∨ k = j3a by simpa using hk) with rfl | hk2; exact hc1_z1; rw [hk2]; exact ha
                · have hne : c1 ≠ j3b := fun e => (mem_sdiff.mp hj3bF).2 (e ▸ hc1U)
                  rw [← tc_card hc, ← card_pair hne]
                  exact card_le_card fun k hk => by rcases (show k = c1 ∨ k = j3b by simpa using hk) with rfl | hk2; exact hc1_z1; rw [hk2]; exact hb
              have hdb1 := d_bound hM z1; have hsp1 := residual_split hA z1; have hr1 := (hz_info z1 hz1Z).2.2.1; have hle1 := (hz_info z1 hz1Z).2.1
              have hac1_1 : ac A z1 = 1 := by omega
              have hpz1_1 : (pz z1).card = 1 := by omega
              have hpz0_3 : (pz x0).card = 3 := by omega
              have hpz0_eq : pz x0 = ai A x0 := eq_of_subset_of_card_le
                (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
                (by change ac A x0 ≤ (pz x0).card; omega)
              have hpz1_eq : pz z1 = ai A z1 := eq_of_subset_of_card_le
                (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
                (by change ac A z1 ≤ (pz z1).card; omega)
              have hc0_not_u0 : c0 ∉ used c A x0 := fun hu => by
                rcases mem_union.mp hu with ht | hp
                · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
                  have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
                    T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
                  exact hx0_not_B₀ (hTB ▸ hx0T)
                · obtain ⟨q, hqA, hx0q, hqc0⟩ := mem_pc.mp hp
                  have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩; rw [← hpz0_eq] at hq_ai
                  exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
              have hc0_not_u1 : c0 ∉ used c A z1 := fun hu => by
                rcases mem_union.mp hu with ht | hp
                · obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ht
                  have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
                    T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
                  obtain ⟨_, htd1_eq⟩ := hz1B₀_forces (hTB ▸ hz1T); omega
                · obtain ⟨q, hqA, hz1q, hqc0⟩ := mem_pc.mp hp
                  have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← hpz1_eq] at hq_ai
                  exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
              exact (mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ c0)).elim hc0_not_u0 hc0_not_u1
          have htd2 : 2 ≤ td M z1 := by
            rw [← tc_card hc, ← card_pair hj3ab]
            exact card_le_card fun k hk => by rcases (show k = j3a ∨ k = j3b by simpa using hk) with rfl | rfl; exact hcase.1; exact hcase.2
          have hdb1 := d_bound hM z1; have hsp1 := residual_split hA z1; have hr1 := (hz_info z1 hz1Z).2.2.1; have hle1 := (hz_info z1 hz1Z).2.1
          have hac1_1 : ac A z1 = 1 := by omega
          have hpz1_1 : (pz z1).card = 1 := by omega
          have hpz0_3 : (pz x0).card = 3 := by omega
          have hpz0_eq : pz x0 = ai A x0 := eq_of_subset_of_card_le
            (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
            (by change ac A x0 ≤ (pz x0).card; omega)
          have hpz1_eq : pz z1 = ai A z1 := eq_of_subset_of_card_le
            (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
            (by change ac A z1 ≤ (pz z1).card; omega)
          have hc0_not_u0 : c0 ∉ used c A x0 := fun hu => by
            rcases mem_union.mp hu with ht | hp
            · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
              have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
                T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
              exact hx0_not_B₀ (hTB ▸ hx0T)
            · obtain ⟨q, hqA, hx0q, hqc0⟩ := mem_pc.mp hp
              have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩; rw [← hpz0_eq] at hq_ai
              exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
          have hc0_not_u1 : c0 ∉ used c A z1 := fun hu => by
            rcases mem_union.mp hu with ht | hp
            · obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ht
              have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
                T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
              obtain ⟨_, htd1_eq⟩ := hz1B₀_forces (hTB ▸ hz1T); omega
            · obtain ⟨q, hqA, hz1q, hqc0⟩ := mem_pc.mp hp
              have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← hpz1_eq] at hq_ai
              exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
          exact (mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ c0)).elim hc0_not_u0 hc0_not_u1
    ·
      have hB₀Y_le2 : (B₀.1 ∩ Y).card ≤ 2 := by
        by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 3 2 = 3 by decide] at this; omega
      have hB₂Y_le2 : (B₂.1 ∩ Y).card ≤ 2 := by
        by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 3 2 = 3 by decide] at this; omega
      have hz1_not_B₀ : z1 ∉ B₀.1 := fun hz1B₀ => by
        obtain ⟨hB₀4, htd1_eq⟩ := hz1B₀_forces hz1B₀
        have hB₀W_le2 : (B₀.1 \ Y).card ≤ 2 := by
          have hsub : B₀.1 \ Y ⊆ (W.erase x0).erase w0 := fun v hv => by
            obtain ⟨hvB, hvY⟩ := mem_sdiff.mp hv
            have hvx : v ≠ x := fun e => hxB₀ (e ▸ hvB)
            have hvx0 : v ≠ x0 := fun e => hx0_not_B₀ (e ▸ hvB)
            have hvw0 : v ≠ w0 := fun e => hw0B₀ (e ▸ hvB)
            exact mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩
          by_cases hw0x0 : w0 = x0
          · exfalso
            have hsp := card_sdiff_add_card_inter B₀.1 Y
            by_cases hY2 : (B₀.1 ∩ Y).card = 2
            · rw [hY2, show Nat.choose 2 2 = 1 by decide] at hmass_02
              have hB₂Y1 : (B₂.1 ∩ Y).card ≤ 1 := by
                by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
              obtain ⟨hWeq, _, _⟩ := hW_cov_of_B2Y1 B₂ hB₂_er hB₂Y1
              have hc1_z1 : c1 ∈ tc c z1 := by
                rcases mem_union.mp (hWeq ▸ hz1W) with h1 | h2
                · exact mem_tc.mpr ⟨B₁, (mem_erase.mp h1).2, hB₁c⟩
                · exact mem_tc.mpr ⟨B₂, (mem_inter.mp h2).1, hB₂c⟩
              have htd2 : 2 ≤ td M z1 := by
                rw [← tc_card hc, ← card_pair hc10]
                exact card_le_card fun k hk => by
                  rcases (show k = c1 ∨ k = c0 by simpa using hk) with rfl | rfl; exact hc1_z1; exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩
              omega
            · have hB₀W3 : (B₀.1 \ Y).card = 3 := by
                have hle := card_le_card hsub; rw [hw0x0, erase_idem, card_erase_of_mem hx0W, hW4] at hle; omega
              have hB₀W_eq : B₀.1 \ Y = W.erase x0 := eq_of_subset_of_card_le (by simpa [hw0x0] using hsub) (by rw [card_erase_of_mem hx0W, hW4, hB₀W3])
              have hx0_not_B₁ : x0 ∉ B₁.1 := fun h =>
                lin_disj_pair_triple hL hM hxx0 hxB₁ h (hw0x0 ▸ hpx_eq ▸ (hA.1 px hpxA).1)
              have hc1_not_tc1 : c1 ∉ tc c z1 := fun ht => by
                have htd2 : 2 ≤ td M z1 := by
                  rw [← tc_card hc, ← card_pair hc10]
                  exact card_le_card fun k hk => by
                    rcases (show k = c1 ∨ k = c0 by simpa using hk) with rfl | rfl; exact ht; exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩
                omega
              have hB₁_eq2 : B₁.1.erase x = (W.erase x0).erase z1 := eq_of_subset_of_card_le (fun w hw => by
                have hwW := hB₁_sub hw
                exact mem_erase.mpr ⟨fun e => hc1_not_tc1 (mem_tc.mpr ⟨B₁, e ▸ (mem_erase.mp hw).2, hB₁c⟩),
                  mem_erase.mpr ⟨fun e => hx0_not_B₁ (e ▸ (mem_erase.mp hw).2), hwW⟩⟩) (by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hz1x0, hz1W⟩), card_erase_of_mem hx0W, hW4]; exact hB₁_ge2)
              have hB₀₁_ne : B₀ ≠ B₁ := fun e => hc10.symm (hB₀_c.symm.trans ((congrArg c e).trans hB₁c))
              have hlin := QuadFrame.linear hL B₀.1 (QuadCore.subset hM (mem_filter.mp B₀.2).1)
                B₁.1 (QuadCore.subset hM (mem_filter.mp B₁.2).1) (fun e => hB₀₁_ne (Subtype.ext e))
              have hsub12 : (W.erase x0).erase z1 ⊆ B₀.1 ∩ B₁.1 := fun w hw =>
                mem_inter.mpr ⟨(mem_sdiff.mp (hB₀W_eq.symm ▸ (mem_erase.mp hw).2)).1, (mem_erase.mp (hB₁_eq2.symm ▸ hw)).2⟩
              have hle2 := card_le_card hsub12
              rw [card_erase_of_mem (mem_erase.mpr ⟨hz1x0, hz1W⟩), card_erase_of_mem hx0W, hW4] at hle2; omega
          · exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_erase.mpr ⟨hw0x0, hw0W⟩), card_erase_of_mem hx0W, hW4])
        have hsp := card_sdiff_add_card_inter B₀.1 Y
        have hB₀Y2 : (B₀.1 ∩ Y).card = 2 := by omega
        rw [hB₀Y2, show Nat.choose 2 2 = 1 by decide] at hmass_02
        have hB₂Y1 : (B₂.1 ∩ Y).card ≤ 1 := by
          by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
        obtain ⟨hWeq, _, _⟩ := hW_cov_of_B2Y1 B₂ hB₂_er hB₂Y1
        have hc1_z1 : c1 ∈ tc c z1 := by
          rcases mem_union.mp (hWeq ▸ hz1W) with h1 | h2
          · exact mem_tc.mpr ⟨B₁, (mem_erase.mp h1).2, hB₁c⟩
          · exact mem_tc.mpr ⟨B₂, (mem_inter.mp h2).1, hB₂c⟩
        have htd2 : 2 ≤ td M z1 := by
          rw [← tc_card hc, ← card_pair hc10]
          exact card_le_card fun k hk => by
            rcases (show k = c1 ∨ k = c0 by simpa using hk) with rfl | rfl; exact hc1_z1; exact mem_tc.mpr ⟨B₀, hz1B₀, hB₀_c⟩
        omega
      have hpz0_2 : (pz x0).card = 2 := by
        by_contra hne2
        have hpz1_2 : (pz z1).card = 2 := by omega
        have hsp1 := residual_split hA z1; have hr1 := (hz_info z1 hz1Z).2.2.1; have hle1 := (hz_info z1 hz1Z).2.1
        have hpd1 := huniq z1 hz1x0; have hac1_2 : ac A z1 = 2 := by omega
        have hpz1_eq : pz z1 = ai A z1 := eq_of_subset_of_card_le
          (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
          (by change ac A z1 ≤ (pz z1).card; omega)
        have hc0_not_pc1 : c0 ∉ pc A z1 := fun hp => by
          obtain ⟨q, hqA, hz1q, hqc0⟩ := mem_pc.mp hp
          have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← hpz1_eq] at hq_ai
          exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq_ai).1).2.1).2 (hqc0 ▸ hc0U)
        have hc0_not_u1 : c0 ∉ used c A z1 := fun hu => by
          rcases mem_union.mp hu with ht | hp
          · obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ht
            have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
              T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
            exact hz1_not_B₀ (hTB ▸ hz1T)
          · exact hc0_not_pc1 hp
        obtain ⟨hdisjY, h01E⟩ := rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq ⟨c0, hc0U, Or.inr hc0_not_u1⟩
        have hB₂Y2 : (B₂.1 ∩ Y).card = 2 := by
          by_contra hne2'; exact hW_cov_kill_disj B₂ hB₂_er (by omega) hdisjY h01E
        rw [hB₂Y2, show Nat.choose 2 2 = 1 by decide] at hmass_02
        have hPY0 : PY.card = 0 := by omega
        have hB₀Y1 : (B₀.1 ∩ Y).card ≤ 1 := by
          by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
        have hB₀_sub2 : B₀.1 \ Y ⊆ (W.erase x0).erase z1 := fun v hv => by
          obtain ⟨hvB, hvY⟩ := mem_sdiff.mp hv
          have hvx : v ≠ x := fun e => hxB₀ (e ▸ hvB)
          have hvx0 : v ≠ x0 := fun e => hx0_not_B₀ (e ▸ hvB)
          have hvz1 : v ≠ z1 := fun e => hz1_not_B₀ (e ▸ hvB)
          exact mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩
        have hB₀W_ge2 : 2 ≤ (B₀.1 \ Y).card := by
          have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2; have hsp := card_sdiff_add_card_inter B₀.1 Y; omega
        have hB₀W_eq : B₀.1 \ Y = (W.erase x0).erase z1 := eq_of_subset_of_card_le hB₀_sub2 (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hz1x0, hz1W⟩), card_erase_of_mem hx0W, hW4]; exact hB₀W_ge2)
        have hw0z1 : w0 ≠ z1 := fun e => hc0_not_pc1 (mem_pc.mpr ⟨px, hpxA, e ▸ by simp [hpx_eq], hpxc0⟩)
        have hw0x0 : w0 = x0 := by
          by_contra hne
          exact hw0B₀ (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hw0z1, mem_erase.mpr ⟨hne, hw0W⟩⟩)).1
        have hbd := color_cover_Y_bound hA c0 Y (nb E z1 ∩ Y) ∅ inter_subset_right
          (fun y hy => (mem_union.mp ((no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)) ▸ mem_univ c0)).resolve_left hc0_not_u1)
          (fun p hpA hpc0 y hyp hyY v hvp _ hvY => by
            exfalso
            have hvx : v ≠ x := fun e => by
              have hpeq : p = px := by
                by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) hxpx
              rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
            have hvx0 : v ≠ x0 := fun e => by
              have hpeq : p = px := by
                by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) (hw0x0 ▸ by simp [hpx_eq])
              rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
            have hvz1 : v ≠ z1 := fun e => hc0_not_u1 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp, hpc0⟩))
            have hvB₀ : v ∈ B₀.1 := (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩)).1
            exact disjoint_left.mp ((hA.1 p hpA).2 B₀ (hB₀_c.trans hpc0.symm)) hvB₀ hvp)
        rw [hcov_c0, inter_comm Y B₀.1, card_empty] at hbd
        change (nb E z1 ∩ Y).card ≤ (B₀.1 ∩ Y).card + 2 * PY.card + 0 at hbd
        have := hdegY3 z1 hz1Z; omega
      have hpz1_1 : (pz z1).card = 1 := by omega
      by_cases h01E : ({x0, z1} : B) ∈ E
      ·
        have hmiss_U : ∃ u ∈ U, u ∉ used c A x0 ∨ u ∉ used c A z1 := by
          by_contra! hboth
          have hc0_pc0 : c0 ∈ pc A x0 := (mem_union.mp (hboth c0 hc0U).1).resolve_left (fun ht => by
            obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
            have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
              T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
            exact hx0_not_B₀ (hTB ▸ hx0T))
          have hc0_pc1 : c0 ∈ pc A z1 := (mem_union.mp (hboth c0 hc0U).2).resolve_left (fun ht => by
            obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ht
            have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
              T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
            exact hz1_not_B₀ (hTB ▸ hz1T))
          obtain ⟨q0, hq0A, hx0q0, hq0c0⟩ := mem_pc.mp hc0_pc0
          obtain ⟨q1, hq1A, hz1q1, hq1c0⟩ := mem_pc.mp hc0_pc1
          have hq0_not : q0 ∉ pz x0 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hq0c0 ▸ hc0U)
          have hq1_not : q1 ∉ pz z1 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hq1c0 ▸ hc0U)
          have hsub0 : insert q0 (pz x0) ⊆ ai A x0 := insert_subset (mem_filter.mpr ⟨hq0A, hx0q0⟩) fun q hq =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
          have hsub1 : insert q1 (pz z1) ⊆ ai A z1 := insert_subset (mem_filter.mpr ⟨hq1A, hz1q1⟩) fun q hq =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
          have hac0_le3 : ac A x0 ≤ 3 := by have := residual_split hA x0; have := (hz_info x0 hx0Z).2.2.1; omega
          have hac1_le2 : ac A z1 ≤ 2 := by have := residual_split hA z1; have := (hz_info z1 hz1Z).2.2.1; have := huniq z1 hz1x0; omega
          have heq0 : insert q0 (pz x0) = ai A x0 := eq_of_subset_of_card_le hsub0 (by rw [card_insert_of_notMem hq0_not, hpz0_2]; exact hac0_le3)
          have heq1 : insert q1 (pz z1) = ai A z1 := eq_of_subset_of_card_le hsub1 (by rw [card_insert_of_notMem hq1_not, hpz1_1]; exact hac1_le2)
          have htd1 : td M z1 ≤ 1 := by
            have := used_card hc hA z1; have := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.2
            have h2 : 2 ≤ ac A z1 := by have := card_le_card hsub1; rw [card_insert_of_notMem hq1_not, hpz1_1] at this; exact this
            omega
          have hc1_tc0 : c1 ∈ tc c x0 := (mem_union.mp (hboth c1 hc1U).1).resolve_right (fun hp => by
            obtain ⟨q, hqA, hx0q, hqc1⟩ := mem_pc.mp hp
            have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩; rw [← heq0] at hq_ai
            rcases mem_insert.mp hq_ai with rfl | hqP
            · exact hc10 (hqc1.symm.trans hq0c0)
            · exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hqP).1).2.1).2 (hqc1 ▸ hc1U))
          have hc1_tc1 : c1 ∈ tc c z1 := (mem_union.mp (hboth c1 hc1U).2).resolve_right (fun hp => by
            obtain ⟨q, hqA, hz1q, hqc1⟩ := mem_pc.mp hp
            have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← heq1] at hq_ai
            rcases mem_insert.mp hq_ai with rfl | hqP
            · exact hc10 (hqc1.symm.trans hq1c0)
            · exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hqP).1).2.1).2 (hqc1 ▸ hc1U))
          have hja_not0 : j3a ∉ tc c x0 := fun ht => by
            have hne : c1 ≠ j3a := fun e => (mem_sdiff.mp hj3aF).2 (e ▸ hc1U)
            have htd2 : 2 ≤ td M x0 := by
              rw [← tc_card hc, ← card_pair hne]
              exact card_le_card fun k hk => by rcases (show k = c1 ∨ k = j3a by simpa using hk) with rfl | hk2; exact hc1_tc0; rw [hk2]; exact ht
            omega
          have hja_not1 : j3a ∉ tc c z1 := fun ht => by
            have hne : c1 ≠ j3a := fun e => (mem_sdiff.mp hj3aF).2 (e ▸ hc1U)
            have htd2 : 2 ≤ td M z1 := by
              rw [← tc_card hc, ← card_pair hne]
              exact card_le_card fun k hk => by rcases (show k = c1 ∨ k = j3a by simpa using hk) with rfl | hk2; exact hc1_tc1; rw [hk2]; exact ht
            omega
          have hja_notP := (hj3_cov j3a hj3aF hj3a_3 hja_not0 hja_not1).2
          have hja_in : j3a ∈ used c A x0 ∨ j3a ∈ used c A z1 := mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ j3a)
          rcases hja_in with h0 | h1
          · obtain ⟨q, hqA, hx0q, hqj⟩ := mem_pc.mp ((mem_union.mp h0).resolve_left hja_not0)
            have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩; rw [← heq0] at hq_ai
            rcases mem_insert.mp hq_ai with rfl | hqP
            · exact (mem_sdiff.mp hj3aF).2 (hqj ▸ hq0c0 ▸ hc0U)
            · exact hja_notP q (mem_filter.mp hqP).1 hqj
          · obtain ⟨q, hqA, hz1q, hqj⟩ := mem_pc.mp ((mem_union.mp h1).resolve_left hja_not1)
            have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← heq1] at hq_ai
            rcases mem_insert.mp hq_ai with rfl | hqP
            · exact (mem_sdiff.mp hj3aF).2 (hqj ▸ hq1c0 ▸ hc0U)
            · exact hja_notP q (mem_filter.mp hqP).1 hqj
        obtain ⟨hdisjY, _⟩ := rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq hmiss_U
        have hB₂Y2 : (B₂.1 ∩ Y).card = 2 := by
          by_contra hne2
          exact hW_cov_kill_disj B₂ hB₂_er (by omega) hdisjY h01E
        rw [hB₂Y2, show Nat.choose 2 2 = 1 by decide] at hmass_02
        have hPY0 : PY.card = 0 := by omega
        have hB₀Y1 : (B₀.1 ∩ Y).card ≤ 1 := by
          by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
        have hB₀_sub2 : B₀.1 \ Y ⊆ (W.erase x0).erase z1 := fun v hv => by
          obtain ⟨hvB, hvY⟩ := mem_sdiff.mp hv
          have hvx : v ≠ x := fun e => hxB₀ (e ▸ hvB)
          have hvx0 : v ≠ x0 := fun e => hx0_not_B₀ (e ▸ hvB)
          have hvz1 : v ≠ z1 := fun e => hz1_not_B₀ (e ▸ hvB)
          exact mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩
        have hB₀W_ge2 : 2 ≤ (B₀.1 \ Y).card := by
          have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2; have hsp := card_sdiff_add_card_inter B₀.1 Y; omega
        have hB₀W_eq : B₀.1 \ Y = (W.erase x0).erase z1 := eq_of_subset_of_card_le hB₀_sub2 (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hz1x0, hz1W⟩), card_erase_of_mem hx0W, hW4]; exact hB₀W_ge2)
        have hw0_in : w0 = x0 ∨ w0 = z1 := by
          by_contra! hne
          exact hw0B₀ (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hne.2, mem_erase.mpr ⟨hne.1, hw0W⟩⟩)).1
        have hc0_both : c0 ∈ pc A x0 ∧ c0 ∈ pc A z1 := by
          rcases hw0_in with hw0x0 | hw0z1
          · refine ⟨mem_pc.mpr ⟨px, hpxA, hw0x0 ▸ by simp [hpx_eq], hpxc0⟩, ?_⟩
            by_contra hc0_not_pc1
            have hc0_not_u1 : c0 ∉ used c A z1 := fun hu => by
              rcases mem_union.mp hu with ht | hp
              · obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ht
                have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
                  T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
                exact hz1_not_B₀ (hTB ▸ hz1T)
              · exact hc0_not_pc1 hp
            have hbd := color_cover_Y_bound hA c0 Y (nb E z1 ∩ Y) ∅ inter_subset_right
              (fun y hy => (mem_union.mp ((no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)) ▸ mem_univ c0)).resolve_left hc0_not_u1)
              (fun p hpA hpc0 y hyp hyY v hvp _ hvY => by
                exfalso
                have hvx : v ≠ x := fun e => by
                  have hpeq : p = px := by
                    by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) hxpx
                  rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
                have hvx0 : v ≠ x0 := fun e => by
                  have hpeq : p = px := by
                    by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) (hw0x0 ▸ by simp [hpx_eq])
                  rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
                have hvz1 : v ≠ z1 := fun e => hc0_not_u1 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp, hpc0⟩))
                have hvB₀ : v ∈ B₀.1 := (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩)).1
                exact disjoint_left.mp ((hA.1 p hpA).2 B₀ (hB₀_c.trans hpc0.symm)) hvB₀ hvp)
            rw [hcov_c0, inter_comm Y B₀.1, card_empty] at hbd
            change (nb E z1 ∩ Y).card ≤ (B₀.1 ∩ Y).card + 2 * PY.card + 0 at hbd
            have := hdegY3 z1 hz1Z; omega
          · refine ⟨?_, mem_pc.mpr ⟨px, hpxA, hw0z1 ▸ by simp [hpx_eq], hpxc0⟩⟩
            by_contra hc0_not_pc0
            have hc0_not_u0 : c0 ∉ used c A x0 := fun hu => by
              rcases mem_union.mp hu with ht | hp
              · obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
                have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
                  T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
                exact hx0_not_B₀ (hTB ▸ hx0T)
              · exact hc0_not_pc0 hp
            have hbd := color_cover_Y_bound hA c0 Y (nb E x0 ∩ Y) ∅ inter_subset_right
              (fun y hy => (mem_union.mp ((no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)) ▸ mem_univ c0)).resolve_left hc0_not_u0)
              (fun p hpA hpc0 y hyp hyY v hvp _ hvY => by
                exfalso
                have hvx : v ≠ x := fun e => by
                  have hpeq : p = px := by
                    by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) hxpx
                  rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
                have hvz1 : v ≠ z1 := fun e => by
                  have hpeq : p = px := by
                    by_contra hne; exact disjoint_left.mp ((hA.2 p hpA px hpxA hne).2 (hpc0.trans hpxc0.symm)) (e ▸ hvp) (hw0z1 ▸ by simp [hpx_eq])
                  rw [hpeq, hpx_eq] at hyp; rcases (show y = x ∨ y = w0 by simpa using hyp) with rfl | rfl; exact hxY hyY; exact hw0Y hyY
                have hvx0 : v ≠ x0 := fun e => hc0_not_u0 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp, hpc0⟩))
                have hvB₀ : v ∈ B₀.1 := (mem_sdiff.mp (hB₀W_eq.symm ▸ mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩)).1
                exact disjoint_left.mp ((hA.1 p hpA).2 B₀ (hB₀_c.trans hpc0.symm)) hvB₀ hvp)
            rw [hcov_c0, inter_comm Y B₀.1, card_empty] at hbd
            change (nb E x0 ∩ Y).card ≤ (B₀.1 ∩ Y).card + 2 * PY.card + 0 at hbd
            have := hdegY3 x0 hx0Z; omega
        obtain ⟨q0, hq0A, hx0q0, hq0c0⟩ := mem_pc.mp hc0_both.1
        obtain ⟨q1, hq1A, hz1q1, hq1c0⟩ := mem_pc.mp hc0_both.2
        have hq0_not : q0 ∉ pz x0 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hq0c0 ▸ hc0U)
        have hq1_not : q1 ∉ pz z1 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hq1c0 ▸ hc0U)
        have hsub0 : insert q0 (pz x0) ⊆ ai A x0 := insert_subset (mem_filter.mpr ⟨hq0A, hx0q0⟩) fun q hq =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        have hsub1 : insert q1 (pz z1) ⊆ ai A z1 := insert_subset (mem_filter.mpr ⟨hq1A, hz1q1⟩) fun q hq =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        have hac0_le3 : ac A x0 ≤ 3 := by have := residual_split hA x0; have := (hz_info x0 hx0Z).2.2.1; omega
        have hac1_le2 : ac A z1 ≤ 2 := by have := residual_split hA z1; have := (hz_info z1 hz1Z).2.2.1; have := huniq z1 hz1x0; omega
        have heq0 : insert q0 (pz x0) = ai A x0 := eq_of_subset_of_card_le hsub0 (by rw [card_insert_of_notMem hq0_not, hpz0_2]; exact hac0_le3)
        have heq1 : insert q1 (pz z1) = ai A z1 := eq_of_subset_of_card_le hsub1 (by rw [card_insert_of_notMem hq1_not, hpz1_1]; exact hac1_le2)
        have htd1 : td M z1 ≤ 1 := by
          have := used_card hc hA z1; have := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.2
          have h2 : 2 ≤ ac A z1 := by have := card_le_card hsub1; rw [card_insert_of_notMem hq1_not, hpz1_1] at this; exact this
          omega
        have hc1_not_pc (v : V) (hv : v = x0 ∨ v = z1) : c1 ∉ pc A v := fun hp => by
          obtain ⟨q, hqA, hvq, hqc1⟩ := mem_pc.mp hp
          rcases hv with hv0 | hv1
          · have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hv0 ▸ hvq⟩; rw [← heq0] at hq_ai
            rcases mem_insert.mp hq_ai with rfl | hqP
            · exact hc10 (hqc1.symm.trans hq0c0)
            · exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hqP).1).2.1).2 (hqc1 ▸ hc1U)
          · have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hv1 ▸ hvq⟩; rw [← heq1] at hq_ai
            rcases mem_insert.mp hq_ai with rfl | hqP
            · exact hc10 (hqc1.symm.trans hq1c0)
            · exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hqP).1).2.1).2 (hqc1 ▸ hc1U)
        have hc1_tc_or : c1 ∈ tc c x0 ∨ c1 ∈ tc c z1 := by
          rcases mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ c1) with h0 | h1
          · exact Or.inl ((mem_union.mp h0).resolve_right (hc1_not_pc x0 (Or.inl rfl)))
          · exact Or.inr ((mem_union.mp h1).resolve_right (hc1_not_pc z1 (Or.inr rfl)))
        have hex_j_miss : ∃ j ∈ F, csz c j = 3 ∧ j ∉ tc c x0 ∧ j ∉ tc c z1 := by
          rcases hc1_tc_or with hc10' | hc11'
          · have hmiss0 (j' : I) (hj'F : j' ∈ F) : j' ∉ tc c x0 := fun ht => by
              have hne : c1 ≠ j' := fun e => (mem_sdiff.mp hj'F).2 (e ▸ hc1U)
              have htd2 : 2 ≤ td M x0 := by
                rw [← tc_card hc, ← card_pair hne]
                exact card_le_card fun k hk => by rcases (show k = c1 ∨ k = j' by simpa using hk) with rfl | hk2; exact hc10'; rw [hk2]; exact ht
              omega
            by_cases ha : j3a ∈ tc c z1
            · refine ⟨j3b, hj3bF, hj3b_3, hmiss0 j3b hj3bF, fun hb => ?_⟩
              have htd2 : 2 ≤ td M z1 := by
                rw [← tc_card hc, ← card_pair hj3ab]
                exact card_le_card fun k hk => by rcases (show k = j3a ∨ k = j3b by simpa using hk) with rfl | rfl <;> assumption
              omega
            · exact ⟨j3a, hj3aF, hj3a_3, hmiss0 j3a hj3aF, ha⟩
          · have hmiss1 (j' : I) (hj'F : j' ∈ F) : j' ∉ tc c z1 := fun ht => by
              have hne : c1 ≠ j' := fun e => (mem_sdiff.mp hj'F).2 (e ▸ hc1U)
              have htd2 : 2 ≤ td M z1 := by
                rw [← tc_card hc, ← card_pair hne]
                exact card_le_card fun k hk => by rcases (show k = c1 ∨ k = j' by simpa using hk) with rfl | hk2; exact hc11'; rw [hk2]; exact ht
              omega
            by_cases ha : j3a ∈ tc c x0
            · refine ⟨j3b, hj3bF, hj3b_3, fun hb => ?_, hmiss1 j3b hj3bF⟩
              have htd2 : 2 ≤ td M x0 := by
                rw [← tc_card hc, ← card_pair hj3ab]
                exact card_le_card fun k hk => by rcases (show k = j3a ∨ k = j3b by simpa using hk) with rfl | rfl <;> assumption
              omega
            · exact ⟨j3a, hj3aF, hj3a_3, ha, hmiss1 j3a hj3aF⟩
        obtain ⟨j, hjF, hj3, hx0j, hz1j⟩ := hex_j_miss
        have hj_notP := (hj3_cov j hjF hj3 hx0j hz1j).2
        rcases mem_union.mp ((no_add hA hmin h01E) ▸ mem_univ j) with h0 | h1
        · obtain ⟨q, hqA, hx0q, hqj⟩ := mem_pc.mp ((mem_union.mp h0).resolve_left hx0j)
          have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩; rw [← heq0] at hq_ai
          rcases mem_insert.mp hq_ai with rfl | hqP
          · exact (mem_sdiff.mp hjF).2 (hqj ▸ hq0c0 ▸ hc0U)
          · exact hj_notP q (mem_filter.mp hqP).1 hqj
        · obtain ⟨q, hqA, hz1q, hqj⟩ := mem_pc.mp ((mem_union.mp h1).resolve_left hz1j)
          have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← heq1] at hq_ai
          rcases mem_insert.mp hq_ai with rfl | hqP
          · exact (mem_sdiff.mp hjF).2 (hqj ▸ hq1c0 ▸ hc0U)
          · exact hj_notP q (mem_filter.mp hqP).1 hqj
      ·
        have hbothU : U ⊆ used c A x0 ∧ U ⊆ used c A z1 := by
          constructor <;> intro u huU <;> by_contra hnot
          · exact h01E (rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq ⟨u, huU, Or.inl hnot⟩).2
          · exact h01E (rdeg7_ne_Z2_disj_edge hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hx0Y hz1x0 hZeq ⟨u, huU, Or.inr hnot⟩).2
        have hc0_pc0 : c0 ∈ pc A x0 := (mem_union.mp (hbothU.1 hc0U)).resolve_left (fun ht => by
          obtain ⟨T, hx0T, hTc0⟩ := mem_tc.mp ht
          have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
            T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
          exact hx0_not_B₀ (hTB ▸ hx0T))
        have hc0_pc1 : c0 ∈ pc A z1 := (mem_union.mp (hbothU.2 hc0U)).resolve_left (fun ht => by
          obtain ⟨T, hz1T, hTc0⟩ := mem_tc.mp ht
          have hTB : T = B₀ := Finset.card_le_one.mp (show (cblk c c0).card ≤ 1 by change csz c c0 ≤ 1; omega)
            T (mem_filter.mpr ⟨mem_attach _ _, hTc0⟩) B₀ hB₀_mem
          exact hz1_not_B₀ (hTB ▸ hz1T))
        obtain ⟨q0, hq0A, hx0q0, hq0c0⟩ := mem_pc.mp hc0_pc0
        obtain ⟨q1, hq1A, hz1q1, hq1c0⟩ := mem_pc.mp hc0_pc1
        have hq0_not : q0 ∉ pz x0 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hq0c0 ▸ hc0U)
        have hq1_not : q1 ∉ pz z1 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).2.1).2 (hq1c0 ▸ hc0U)
        have hsub0 : insert q0 (pz x0) ⊆ ai A x0 := insert_subset (mem_filter.mpr ⟨hq0A, hx0q0⟩) fun q hq =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        have hsub1 : insert q1 (pz z1) ⊆ ai A z1 := insert_subset (mem_filter.mpr ⟨hq1A, hz1q1⟩) fun q hq =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        have hac0_le3 : ac A x0 ≤ 3 := by have := residual_split hA x0; have := (hz_info x0 hx0Z).2.2.1; omega
        have hac1_le2 : ac A z1 ≤ 2 := by have := residual_split hA z1; have := (hz_info z1 hz1Z).2.2.1; have := huniq z1 hz1x0; omega
        have heq0 : insert q0 (pz x0) = ai A x0 := eq_of_subset_of_card_le hsub0 (by rw [card_insert_of_notMem hq0_not, hpz0_2]; exact hac0_le3)
        have heq1 : insert q1 (pz z1) = ai A z1 := eq_of_subset_of_card_le hsub1 (by rw [card_insert_of_notMem hq1_not, hpz1_1]; exact hac1_le2)
        have hac1_2 : ac A z1 = 2 := by
          have h := card_le_card hsub1; rw [card_insert_of_notMem hq1_not, hpz1_1] at h; change 2 ≤ ac A z1 at h; omega
        have htd1 : td M z1 ≤ 1 := by have := used_card hc hA z1; have := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.2; omega
        have hc1_tc0 : c1 ∈ tc c x0 := (mem_union.mp (hbothU.1 hc1U)).resolve_right (fun hp => by
          obtain ⟨q, hqA, hx0q, hqc1⟩ := mem_pc.mp hp
          have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hx0q⟩; rw [← heq0] at hq_ai
          rcases mem_insert.mp hq_ai with rfl | hqP
          · exact hc10 (hqc1.symm.trans hq0c0)
          · exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hqP).1).2.1).2 (hqc1 ▸ hc1U))
        have hc1_tc1 : c1 ∈ tc c z1 := (mem_union.mp (hbothU.2 hc1U)).resolve_right (fun hp => by
          obtain ⟨q, hqA, hz1q, hqc1⟩ := mem_pc.mp hp
          have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hz1q⟩; rw [← heq1] at hq_ai
          rcases mem_insert.mp hq_ai with rfl | hqP
          · exact hc10 (hqc1.symm.trans hq1c0)
          · exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hqP).1).2.1).2 (hqc1 ▸ hc1U))
        have hdeg4 (v w : V) (hvZ : v ∈ Z) (hwZ : w ∈ Z) (hvw : v ≠ w) (hnot : ({v, w} : B) ∉ E) : 4 ≤ (nb E v ∩ Y).card := by
          have hsub : nb E v ⊆ (nb E v ∩ Y) ∪ (W \ ({v, w} : B)) := fun a ha => by
            by_cases haY : a ∈ Y
            · exact mem_union_left _ (mem_inter.mpr ⟨ha, haY⟩)
            · have hax : a ≠ x := fun e => by
                subst e; have h := mem_nb.mp ha; rw [pair_comm] at h
                exact (mem_sdiff.mp (hZW hvZ)).2 (mem_insert_of_mem (mem_nb.mpr h))
              have hav : a ≠ v := fun e => not_self_nb v (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ ha))).1)
              have haw : a ≠ w := fun e => hnot (e ▸ mem_nb.mp ha)
              exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hax, haY]⟩, by simp [hav, haw]⟩)
          have hle := (card_le_card hsub).trans (card_union_le _ _)
          rw [nb_card hrem2, card_sdiff_of_subset (by intro a ha; rcases (show a = v ∨ a = w by simpa using ha) with rfl | rfl; exact hZW hvZ; exact hZW hwZ),
            hW4, card_pair hvw] at hle
          have := (hz_info v hvZ).2.2.1; change rdeg M A v ≤ _ at hle; omega
        have h4x0 := hdeg4 x0 z1 hx0Z hz1Z hz1x0.symm h01E
        let W2 := (W.erase x0).erase z1
        have hW2_card : W2.card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hz1x0, hz1W⟩), card_erase_of_mem hx0W, hW4]
        have hkill_NY (hPdisj0 : Pdisj.card = 0) (hB₀Y2 : (B₀.1 ∩ Y).card = 2)
            (hB₀W2 : 1 ≤ (B₀.1 ∩ W2).card) (hwstar : ∃ w ∈ W2, ({z1, w} : B) ∈ E) : False := by
          have hnot_tcF (v : V) (hv : v = x0 ∨ v = z1) (j : I) (hjF : j ∈ F) : j ∉ tc c v := fun ht => by
            have hne : c1 ≠ j := fun e => (mem_sdiff.mp hjF).2 (e ▸ hc1U)
            have htd2 : 2 ≤ td M v := by
              rw [← tc_card hc, ← card_pair hne]
              exact card_le_card fun k hk => by
                rcases (show k = c1 ∨ k = j by simpa using hk) with rfl | hk2
                · rcases hv with rfl | rfl; exact hc1_tc0; exact hc1_tc1
                · rw [hk2]; exact ht
            rcases hv with rfl | rfl <;> omega
          have hja_notP := (hj3_cov j3a hj3aF hj3a_3 (hnot_tcF x0 (Or.inl rfl) j3a hj3aF) (hnot_tcF z1 (Or.inr rfl) j3a hj3aF)).2
          have hjb_notP := (hj3_cov j3b hj3bF hj3b_3 (hnot_tcF x0 (Or.inl rfl) j3b hj3bF) (hnot_tcF z1 (Or.inr rfl) j3b hj3bF)).2
          have hex_f5 : ∃ f5 ∈ F, f5 ∉ used c A z1 ∧ ∃ p ∈ pz x0, p.2 = f5 := by
            have hinj : (pz x0).card ≤ ((pz x0).image Prod.snd).card := by
              rw [card_image_of_injOn (fun p1 h1 p2 h2 heq => by
                by_contra hne
                have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
                exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp (mem_filter.mp h1').1).1 p2 (mem_filter.mp (mem_filter.mp h2').1).1 hne).2 heq)
                  (mem_filter.mp h1').2 (mem_filter.mp h2').2)]
            have h1_z1 : ((used c A z1) ∩ F).card ≤ 1 := by
              have hsp := card_sdiff_add_card_inter (used c A z1) U
              have h1 : used c A z1 \ U = used c A z1 ∩ F := by ext i; simp [U, F]
              have huz3 := (hz_info z1 hz1Z).2.2.2.1 hz1x0 |>.2
              rw [h1, inter_eq_right.mpr hbothU.2, hux2] at hsp; omega
            have hdiff : (((pz x0).image Prod.snd) \ (used c A z1 ∩ F)).Nonempty :=
              card_pos.mp (by
                have hle := card_sdiff_add_card_inter ((pz x0).image Prod.snd) (used c A z1 ∩ F)
                have hle2 : (((pz x0).image Prod.snd) ∩ (used c A z1 ∩ F)).card ≤ 1 := (card_le_card inter_subset_right).trans h1_z1
                omega)
            obtain ⟨f5, hf5⟩ := hdiff
            obtain ⟨hf5im, hf5not⟩ := mem_sdiff.mp hf5
            obtain ⟨p, hp0, rfl⟩ := mem_image.mp hf5im
            have hf5F : p.2 ∈ F := (mem_filter.mp (mem_filter.mp hp0).1).2.1
            exact ⟨p.2, hf5F, fun h => hf5not (mem_inter.mpr ⟨h, hf5F⟩), p, hp0, rfl⟩
          obtain ⟨f5, hf5F, hf5_not_z1, p5, hp5, hp5c⟩ := hex_f5
          have hf5_le2 : csz c f5 ≤ 2 := by
            have h3 := hcsz3 f5
            by_contra! hgt2
            exact (hj3_cov f5 hf5F (by omega) (hnot_tcF x0 (Or.inl rfl) f5 hf5F) (hnot_tcF z1 (Or.inr rfl) f5 hf5F)).2
              p5 (mem_filter.mp hp5).1 hp5c
          have hdisj_RB₀ : Disjoint R {B₀} := disjoint_singleton_right.mpr fun h =>
            (mem_sdiff.mp (mem_filter.mp h).2).2 (hB₀_c ▸ hc0U)
          have hPY_all := pairs_in_Y_le_of_mass hL hM (R ∪ {B₀}) Y
          rw [hY7, show Nat.choose 7 2 = 21 by decide, sum_union hdisj_RB₀, sum_singleton, hB₀Y2,
            show Nat.choose 2 2 = 1 by decide] at hPY_all
          have hR_ch20 : ∑ b ∈ R, (b.1 ∩ Y).card.choose 2 ≤ 20 := by omega
          have hReq_Y := (sum_cover_inter_le_mass hL hM hc F Y).2.1
          change ∑ b ∈ R, (b.1 ∩ Y).card = ∑ i ∈ F, (Y ∩ cover c i).card at hReq_Y
          have htotY : (∑ i ∈ F, (Y \ cover c i).card) + (∑ i ∈ F, (Y ∩ cover c i).card) = 28 := by
            rw [← sum_add_distrib]
            calc ∑ i ∈ F, ((Y \ cover c i).card + (Y ∩ cover c i).card)
                = ∑ _i ∈ F, 7 := sum_congr rfl fun i _ => by rw [card_sdiff_add_card_inter, hY7]
              _ = 28 := by rw [sum_const, smul_eq_mul, hF4]
          have hPge := P_ge_sum_sdiff_cover hA hmin (F := F) Subset.rfl (by
            intro p hp
            obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hp
            have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
            refine ⟨y, ⟨hy, by simp [he]⟩, fun w ⟨hwY, hwp⟩ => ?_⟩
            rw [he] at hwp; exact (show w = y ∨ w = z by simpa using hwp).resolve_right (fun e => hzY' (e ▸ hwY)))
          change ∑ i ∈ F, (Y \ cover c i).card ≤ P.card at hPge
          have hR_Y25 : 25 ≤ ∑ b ∈ R, (b.1 ∩ Y).card := by omega
          have hpt_slack (b : ↑(Triples M)) (_ : b ∈ R) :
              2 * (b.1 ∩ Y).card + (if (b.1 ∩ Y).card = 2 ∨ (b.1 ∩ Y).card = 3 then 0 else 1) ≤
                (b.1 ∩ Y).card.choose 2 + 3 := by
            have h4 : (b.1 ∩ Y).card ≤ 4 :=
              (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1))
            set k := (b.1 ∩ Y).card; interval_cases k <;> decide
          have hslack := sum_le_sum hpt_slack
          rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hR10] at hslack
          have hR_Y_eq25 : ∑ b ∈ R, (b.1 ∩ Y).card = 25 := by omega
          have hR_23 (b : ↑(Triples M)) (hbR : b ∈ R) : (b.1 ∩ Y).card = 2 ∨ (b.1 ∩ Y).card = 3 := by
            by_contra hnot
            have h1 : 1 ≤ ∑ t ∈ R, (if (t.1 ∩ Y).card = 2 ∨ (t.1 ∩ Y).card = 3 then 0 else 1) := by
              have hle := single_le_sum (f := fun t : ↑(Triples M) => if (t.1 ∩ Y).card = 2 ∨ (t.1 ∩ Y).card = 3 then 0 else 1)
                (fun _ _ => Nat.zero_le _) hbR
              rw [if_neg hnot] at hle; exact hle
            omega
          obtain ⟨wstar, hwstarW2, hz1_wstar⟩ := hwstar
          have hf5_wstar : f5 ∈ used c A wstar :=
            (mem_union.mp ((no_add hA hmin hz1_wstar) ▸ mem_univ f5)).resolve_left hf5_not_z1
          have hf5_not_pc_wstar : f5 ∉ pc A wstar := fun hp => by
            obtain ⟨q, hqA, hqw, hqf5⟩ := mem_pc.mp hp
            have hdisj : Disjoint q.1 Ssub := disjoint_left.mpr fun v hvq hvS => by
              rcases (show v = x ∨ v = x0 ∨ v = z1 by simpa [Ssub] using hvS) with hvx | hvx0 | hvz1
              · exact (mem_sdiff.mp hf5F).2 (mem_union_right _ (mem_pc.mpr ⟨q, hqA, hvx ▸ hvq, hqf5⟩))
              · have hq_ai : q ∈ ai A x0 := mem_filter.mpr ⟨hqA, hvx0 ▸ hvq⟩; rw [← heq0] at hq_ai
                rcases mem_insert.mp hq_ai with rfl | hqP
                · exact (mem_sdiff.mp hf5F).2 (hqf5 ▸ hq0c0 ▸ hc0U)
                · obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hqP).1
                  have hwm : wstar ∈ ({y, z} : B) := he ▸ hqw
                  rcases (show wstar = y ∨ wstar = z by simpa using hwm) with hwy | hwz
                  · exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hwstarW2).2).2).2 (mem_insert_of_mem (hwy ▸ hy))
                  · have hzZ : z ∈ Z := mem_biUnion.mpr ⟨q, (mem_filter.mp hqP).1, mem_sdiff.mpr ⟨by simp [he], fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)⟩⟩
                    rw [hZeq'] at hzZ
                    rcases (show z = x0 ∨ z = z1 by simpa using hzZ) with hzx0 | hzz1
                    · exact (mem_erase.mp (mem_erase.mp hwstarW2).2).1 (hwz.trans hzx0)
                    · exact (mem_erase.mp hwstarW2).1 (hwz.trans hzz1)
              · exact hf5_not_z1 (mem_union_right _ (mem_pc.mpr ⟨q, hqA, hvz1 ▸ hvq, hqf5⟩))
            exact notMem_empty q.1 (card_eq_zero.mp hPdisj0 ▸ mem_filter.mpr ⟨(hA.1 q hqA).1, hdisj⟩)
          obtain ⟨bf, hws_bf, hbf_c⟩ := mem_tc.mp ((mem_union.mp hf5_wstar).resolve_right hf5_not_pc_wstar)
          have hbf_R : bf ∈ R := mem_filter.mpr ⟨mem_attach _ _, hbf_c.symm ▸ hf5F⟩
          have hf5_sdiff1 : (Y \ cover c f5).card ≤ 1 := by
            have hsub : Y \ cover c f5 ⊆ p5.1 ∩ Y := fun y hy => by
              obtain ⟨hyY, hyNot⟩ := mem_sdiff.mp hy
              have hf5y : f5 ∈ used c A y := (mem_union.mp ((no_add hA hmin (mem_nb.mp hyY)) ▸ mem_univ f5)).resolve_left (mem_sdiff.mp hf5F).2
              obtain ⟨q, hqA, hyq, hqf5⟩ := mem_pc.mp ((mem_union.mp hf5y).resolve_left (fun ht => hyNot (mem_cover_iff.mpr ht)))
              have hqP : q ∈ P := mem_filter.mpr ⟨hqA, hqf5.symm ▸ hf5F, ⟨y, mem_inter.mpr ⟨hyq, hyY⟩⟩⟩
              obtain ⟨y', hy', z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hqP
              have hzZ : z ∈ Z := mem_biUnion.mpr ⟨q, hqP, mem_sdiff.mpr ⟨by simp [he], fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)⟩⟩
              rw [hZeq'] at hzZ
              have hzx0 : z = x0 := (show z = x0 ∨ z = z1 by simpa using hzZ).resolve_right (fun e =>
                hf5_not_z1 (mem_union_right _ (mem_pc.mpr ⟨q, hqA, e ▸ by simp [he], hqf5⟩)))
              have hqeq : q = p5 := by
                by_contra hne
                exact disjoint_left.mp ((hA.2 q hqA p5 (mem_filter.mp (mem_filter.mp hp5).1).1 hne).2 (hqf5.trans hp5c.symm))
                  (hzx0 ▸ by simp [he]) (mem_filter.mp hp5).2
              exact mem_inter.mpr ⟨hqeq ▸ hyq, hyY⟩
            have hp5Y1 : (p5.1 ∩ Y).card = 1 := by
              obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hp5).1
              have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
              have : p5.1 ∩ Y = {y} := by
                ext v; simp only [mem_inter, mem_singleton, he, mem_insert]
                exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun e => hzY' (e ▸ h2)), fun h => by subst h; exact ⟨Or.inl rfl, hy⟩⟩
              rw [this, card_singleton]
            exact (card_le_card hsub).trans hp5Y1.le
          have hf5_cov6 : 6 ≤ (Y ∩ cover c f5).card := by
            have := card_sdiff_add_card_inter Y (cover c f5); omega
          have hbf_Y3 : (bf.1 ∩ Y).card = 3 := by
            have hsum := cover_inter_card_eq_sum hc f5 Y
            have hbf_mem : bf ∈ cblk c f5 := mem_filter.mpr ⟨mem_attach _ _, hbf_c⟩
            rw [← add_sum_erase (cblk c f5) (fun b => (b.1 ∩ Y).card) hbf_mem] at hsum
            have her_le : ∑ b ∈ (cblk c f5).erase bf, (b.1 ∩ Y).card ≤ 3 * (csz c f5 - 1) := by
              calc ∑ b ∈ (cblk c f5).erase bf, (b.1 ∩ Y).card
                  ≤ ∑ _b ∈ (cblk c f5).erase bf, 3 := sum_le_sum fun b hb => by
                    have hbR : b ∈ R := mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp (mem_erase.mp hb).2).2.symm ▸ hf5F⟩
                    rcases hR_23 b hbR with h | h <;> omega
                _ = 3 * (csz c f5 - 1) := by rw [sum_const, smul_eq_mul, mul_comm, card_erase_of_mem hbf_mem]; rfl
            have hbf_le3 : (bf.1 ∩ Y).card ≤ 3 := by rcases hR_23 bf hbf_R with h | h <;> omega
            omega
          have hbf_card4 : bf.1.card = 4 := by
            have hdisj : Disjoint (bf.1 ∩ Y) {wstar} := disjoint_singleton_right.mpr fun h =>
              (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hwstarW2).2).2).2 (mem_insert_of_mem (mem_inter.mp h).2)
            have hsub : (bf.1 ∩ Y) ∪ {wstar} ⊆ bf.1 := union_subset inter_subset_left (singleton_subset_iff.mpr hws_bf)
            have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, hbf_Y3, card_singleton] at hle
            have h4 := QuadFrame.maxSize hL bf.1 (QuadCore.subset hM (mem_filter.mp bf.2).1); omega
          have hNY_ub : ∑ b ∈ (Triples M).attach, (b.1 ∩ W2).card * (b.1 ∩ Y).card ≤ 14 := by
            have hswap : ∑ b ∈ (Triples M).attach, (b.1 ∩ W2).card * (b.1 ∩ Y).card =
                ∑ w ∈ W2, ∑ b ∈ (Triples M).attach.filter (fun b => w ∈ b.1), (b.1 ∩ Y).card := by
              calc ∑ b ∈ (Triples M).attach, (b.1 ∩ W2).card * (b.1 ∩ Y).card
                  = ∑ b ∈ (Triples M).attach, ∑ w ∈ W2, (if w ∈ b.1 then (b.1 ∩ Y).card else 0) :=
                    sum_congr rfl fun b _ => by
                      rw [← sum_filter, sum_const, smul_eq_mul, inter_comm]; rfl
                _ = ∑ w ∈ W2, ∑ b ∈ (Triples M).attach, (if w ∈ b.1 then (b.1 ∩ Y).card else 0) := sum_comm
                _ = ∑ w ∈ W2, ∑ b ∈ (Triples M).attach.filter (fun b => w ∈ b.1), (b.1 ∩ Y).card :=
                    sum_congr rfl fun w _ => (sum_filter _ _).symm
            rw [hswap]
            have hpt_w (w : V) (_ : w ∈ W2) :
                ∑ b ∈ (Triples M).attach.filter (fun b => w ∈ b.1), (b.1 ∩ Y).card ≤ 7 := by
              have hdisj : Set.PairwiseDisjoint (↑((Triples M).attach.filter fun b => w ∈ b.1) : Set ↑(Triples M))
                  (fun b => b.1 ∩ Y) := fun b1 h1 b2 h2 hne => by
                change Disjoint (b1.1 ∩ Y) (b2.1 ∩ Y)
                rw [disjoint_left]; intro y hy1 hy2
                have hw1 := (mem_filter.mp (mem_coe.mp h1)).2; have hw2 := (mem_filter.mp (mem_coe.mp h2)).2
                have hlin := QuadFrame.linear hL b1.1 (QuadCore.subset hM (mem_filter.mp b1.2).1)
                  b2.1 (QuadCore.subset hM (mem_filter.mp b2.2).1) (fun e => hne (Subtype.ext e))
                have hwy : w ≠ y := fun e => (mem_sdiff.mp (mem_erase.mp (mem_erase.mp ‹w ∈ W2›).2).2).2 (mem_insert_of_mem (e ▸ (mem_inter.mp hy1).2))
                have hsub : ({w, y} : B) ⊆ b1.1 ∩ b2.1 := fun v hv => by
                  rcases (show v = w ∨ v = y by simpa using hv) with rfl | rfl
                  · exact mem_inter.mpr ⟨hw1, hw2⟩
                  · exact mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp hy2).1⟩
                have hle := card_le_card hsub; rw [card_pair hwy] at hle; omega
              rw [← card_biUnion hdisj]
              exact (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans hY7.le
            calc ∑ w ∈ W2, ∑ b ∈ (Triples M).attach.filter (fun b => w ∈ b.1), (b.1 ∩ Y).card
                ≤ ∑ _w ∈ W2, 7 := sum_le_sum hpt_w
              _ = 14 := by rw [sum_const, smul_eq_mul, hW2_card]
          have hR_W2_sum : 6 ≤ ∑ b ∈ R, (b.1 ∩ W2).card := by
            have hpt (b : ↑(Triples M)) (hbR : b ∈ R) : b.1.card ≤ (b.1 ∩ Y).card + (b.1 ∩ W2).card := by
              have hsub : b.1 ⊆ (b.1 ∩ Y) ∪ (b.1 ∩ W2) := fun v hv => by
                by_cases hvY : v ∈ Y
                · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
                · have hvx : v ≠ x := fun e => (mem_sdiff.mp (mem_filter.mp hbR).2).2 (mem_union_left _ (mem_tc.mpr ⟨b, e ▸ hv, rfl⟩))
                  have hvx0 : v ≠ x0 := fun e => hnot_tcF x0 (Or.inl rfl) (c b) (mem_filter.mp hbR).2 (mem_tc.mpr ⟨b, e ▸ hv, rfl⟩)
                  have hvz1 : v ≠ z1 := fun e => hnot_tcF z1 (Or.inr rfl) (c b) (mem_filter.mp hbR).2 (mem_tc.mpr ⟨b, e ▸ hv, rfl⟩)
                  exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩⟩)
              exact (card_le_card hsub).trans (card_union_le _ _)
            have hs := sum_le_sum hpt
            rw [sum_add_distrib, hR_Y_eq25] at hs
            have hsz31 : 31 ≤ ∑ b ∈ R, b.1.card := by
              rw [← add_sum_erase R (fun b => b.1.card) hbf_R, hbf_card4]
              have h27 : 27 ≤ ∑ b ∈ R.erase bf, b.1.card := by
                calc 27 = ∑ _b ∈ R.erase bf, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hbf_R, hR10]
                  _ ≤ ∑ b ∈ R.erase bf, b.1.card := sum_le_sum fun b _ => (mem_filter.mp b.2).2
              omega
            omega
          have hR_lb : 13 ≤ ∑ b ∈ R, (b.1 ∩ W2).card * (b.1 ∩ Y).card := by
            have hbf_W2 : 1 ≤ (bf.1 ∩ W2).card := card_pos.mpr ⟨wstar, mem_inter.mpr ⟨hws_bf, hwstarW2⟩⟩
            have hpt (b : ↑(Triples M)) (hbR : b ∈ R) :
                2 * (b.1 ∩ W2).card + (if b = bf then 1 else 0) ≤ (b.1 ∩ W2).card * (b.1 ∩ Y).card := by
              split_ifs with hbf_eq
              · subst hbf_eq; rw [hbf_Y3]; omega
              · rcases hR_23 b hbR with h2 | h3
                · rw [h2]; omega
                · rw [h3]; omega
            have hs := sum_le_sum hpt
            rw [sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos hbf_R] at hs; omega
          have hNY_lb : 15 ≤ ∑ b ∈ (Triples M).attach, (b.1 ∩ W2).card * (b.1 ∩ Y).card := by
            have hsub : insert B₀ R ⊆ (Triples M).attach := fun _ _ => mem_attach _ _
            have hle := sum_le_sum_of_subset_of_nonneg
              (f := fun b : ↑(Triples M) => (b.1 ∩ W2).card * (b.1 ∩ Y).card) hsub (fun _ _ _ => Nat.zero_le _)
            have hB₀_not_R : B₀ ∉ R := fun h => (mem_sdiff.mp (mem_filter.mp h).2).2 (hB₀_c ▸ hc0U)
            rw [sum_insert hB₀_not_R, hB₀Y2] at hle; omega
          omega
        by_cases hw0_in : w0 = x0 ∨ w0 = z1
        · rcases hw0_in with hw0x0 | hw0z1
          · have hx0_not_B₁ : x0 ∉ B₁.1 := fun h =>
              lin_disj_pair_triple hL hM hxx0 hxB₁ h (hw0x0 ▸ hpx_eq ▸ (hA.1 px hpxA).1)
            have hx0_B₂ : x0 ∈ B₂.1 := by
              obtain ⟨T, hx0T, hTc1⟩ := mem_tc.mp hc1_tc0
              have hTne : T ≠ B₁ := fun e => hx0_not_B₁ (e ▸ hx0T)
              have hTeq : T = B₂ := Finset.card_le_one.mp (show ((cblk c c1).erase B₁).card ≤ 1 by
                change (cblk c c1).card = 2 at hc1_2; rw [card_erase_of_mem hB₁_mem, hc1_2])
                T (mem_erase.mpr ⟨hTne, mem_filter.mpr ⟨mem_attach _ _, hTc1⟩⟩) B₂ hB₂_er
              exact hTeq ▸ hx0T
            have hdisj12 : Disjoint B₂.1 B₁.1 := disjoint_left.mpr fun v hv2 hv1 =>
              hc B₂ B₁ (mem_erase.mp hB₂_er).1 ⟨v, mem_inter.mpr ⟨hv2, hv1⟩⟩ (hB₂c.trans hB₁c.symm)
            let PY0 := (pz x0).biUnion fun p => p.1 ∩ Y
            have hPY0_card : PY0.card = 2 := by
              have h1 : ∀ p ∈ pz x0, (p.1 ∩ Y).card = 1 := fun p hp => by
                obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hp).1
                have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
                have : p.1 ∩ Y = {y} := by
                  ext v; simp only [mem_inter, mem_singleton, he, mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun e => hzY' (e ▸ h2)), fun h => by subst h; exact ⟨Or.inl rfl, hy⟩⟩
                rw [this, card_singleton]
              rw [card_biUnion (fun p1 hp1 p2 hp2 hne => by
                change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
                have hx0p1 := (mem_filter.mp hp1).2; have hx0p2 := (mem_filter.mp hp2).2
                have hp1e : p1.1 = {x0, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = x0 ∨ v = y by simpa using hv) with rfl | rfl; exact hx0p1; exact (mem_inter.mp hy1).1)
                  (by rw [card_pair (by rintro rfl; exact hx0Y (mem_inter.mp hy1).2), pair2 (hA.1 p1 (mem_filter.mp (mem_filter.mp hp1).1).1).1])).symm
                have hp2e : p2.1 = {x0, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = x0 ∨ v = y by simpa using hv) with rfl | rfl; exact hx0p2; exact (mem_inter.mp hy2).1)
                  (by rw [card_pair (by rintro rfl; exact hx0Y (mem_inter.mp hy2).2), pair2 (hA.1 p2 (mem_filter.mp (mem_filter.mp hp2).1).1).1])).symm
                exact (hA.2 p1 (mem_filter.mp (mem_filter.mp hp1).1).1 p2 (mem_filter.mp (mem_filter.mp hp2).1).1 hne).1 (hp1e.trans hp2e.symm))]
              calc ∑ p ∈ pz x0, (p.1 ∩ Y).card = ∑ _p ∈ pz x0, 1 := sum_congr rfl h1
                _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hpz0_2]
            have hdisj_EP : Disjoint (nb E x0 ∩ Y) PY0 := disjoint_left.mpr fun y hyE hyP => by
              obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp hyP
              have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
              have hpe : p.1 = {x0, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = x0 ∨ v = y by simpa using hv) with rfl | rfl; exact (mem_filter.mp hp).2; exact (mem_inter.mp hyp).1)
                (by rw [card_pair (by rintro rfl; exact hx0Y (mem_inter.mp hyp).2), pair2 (hA.1 p hpA).1])).symm
              exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hyE).1)).2 (mem_image.mpr ⟨p, hpA, hpe⟩)
            have hdisj_B2 : Disjoint ((nb E x0 ∩ Y) ∪ PY0) (B₂.1 ∩ Y) := disjoint_left.mpr fun y hy1 hy2 => by
              have hyx0 : y ≠ x0 := fun e => hx0Y (e ▸ (mem_inter.mp hy2).2)
              rcases mem_union.mp hy1 with hE | hP
              · exact lin_disj_pair_triple hL hM hyx0.symm hx0_B₂ (mem_inter.mp hy2).1 (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hE).1)).1
              · obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp hP
                have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
                have hpe : p.1 = {x0, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = x0 ∨ v = y by simpa using hv) with rfl | rfl; exact (mem_filter.mp hp).2; exact (mem_inter.mp hyp).1)
                  (by rw [card_pair hyx0.symm, pair2 (hA.1 p hpA).1])).symm
                exact lin_disj_pair_triple hL hM hyx0.symm hx0_B₂ (mem_inter.mp hy2).1 (hpe ▸ (hA.1 p hpA).1)
            have hun_le : (nb E x0 ∩ Y).card + 2 + (B₂.1 ∩ Y).card ≤ 7 := by
              have hsub : ((nb E x0 ∩ Y) ∪ PY0) ∪ (B₂.1 ∩ Y) ⊆ Y := union_subset (union_subset inter_subset_right (by intro y hy; obtain ⟨_, _, h⟩ := mem_biUnion.mp hy; exact (mem_inter.mp h).2)) inter_subset_right
              have hle := card_le_card hsub
              rw [card_union_of_disjoint hdisj_B2, card_union_of_disjoint hdisj_EP, hPY0_card, hY7] at hle; exact hle
            have hB₂Y_ge1 : 1 ≤ (B₂.1 ∩ Y).card := by
              have hB₂_sub : B₂.1 ⊆ (B₂.1 ∩ Y) ∪ (W \ B₁.1.erase x) := fun v hv => by
                by_cases hvY : v ∈ Y
                · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
                · have hvx : v ≠ x := fun e => disjoint_left.mp hdisj12 hv (e ▸ hxB₁)
                  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩,
                    fun h => disjoint_left.mp hdisj12 hv (mem_erase.mp h).2⟩)
              have h3 : 3 ≤ B₂.1.card := (mem_filter.mp B₂.2).2
              have hle := (card_le_card hB₂_sub).trans (card_union_le _ _)
              rw [card_sdiff_of_subset hB₁_sub, hW4] at hle; omega
            have hB₂Y1 : (B₂.1 ∩ Y).card = 1 := by omega
            have h4x0_eq : (nb E x0 ∩ Y).card = 4 := by omega
            obtain ⟨hWeq, hdisjW12, hB₂W2⟩ := hW_cov_of_B2Y1 B₂ hB₂_er (by omega)
            have hB₂_no_W2 : ∀ w ∈ W2, w ∉ B₂.1 := fun w hwW2 hwB₂ => by
              have hwW : w ∈ W := (mem_erase.mp (mem_erase.mp hwW2).2).2
              have hwx0 : w ≠ x0 := (mem_erase.mp (mem_erase.mp hwW2).2).1
              have hwz1 : w ≠ z1 := (mem_erase.mp hwW2).1
              have hnotw : ({x0, w} : B) ∉ E := fun hE =>
                lin_disj_pair_triple hL hM hwx0.symm hx0_B₂ hwB₂ (mem_sdiff.mp hE).1
              have hsub : nb E x0 ⊆ (nb E x0 ∩ Y) ∪ (W2.erase w) := fun v hv => by
                by_cases hvY : v ∈ Y
                · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
                · have hvx : v ≠ x := fun e => by subst e; have h := mem_nb.mp hv; rw [pair_comm] at h; exact hx0Y (mem_nb.mpr h)
                  have hvx0 : v ≠ x0 := fun e => not_self_nb x0 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hv))).1)
                  have hvz1 : v ≠ z1 := fun e => h01E (e ▸ mem_nb.mp hv)
                  have hvw : v ≠ w := fun e => hnotw (e ▸ mem_nb.mp hv)
                  exact mem_union_right _ (mem_erase.mpr ⟨hvw, mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩⟩)
              have hle := (card_le_card hsub).trans (card_union_le _ _)
              rw [nb_card hrem2, card_erase_of_mem hwW2, hW2_card] at hle
              have := (hz_info x0 hx0Z).2.2.1; change rdeg M A x0 ≤ _ at hle; omega
            have hB₂W_sub : B₂.1 ∩ W ⊆ {x0, z1} := fun v hv => by
              obtain ⟨hvB, hvW⟩ := mem_inter.mp hv
              by_contra hnot
              exact hB₂_no_W2 v (mem_erase.mpr ⟨fun e => hnot (by simp [e]), mem_erase.mpr ⟨fun e => hnot (by simp [e]), hvW⟩⟩) hvB
            have hB₂W_eq : B₂.1 ∩ W = {x0, z1} := eq_of_subset_of_card_le hB₂W_sub (by rw [card_pair hz1x0.symm]; exact hB₂W2)
            have hz1_B₂ : z1 ∈ B₂.1 := (mem_inter.mp (show z1 ∈ B₂.1 ∩ W by rw [hB₂W_eq]; simp)).1
            have hB₁_eq_W2 : B₁.1.erase x = W2 := by
              ext w; constructor
              · intro hw; have hwW := hB₁_sub hw
                have hnot2 : w ∉ B₂.1 ∩ W := fun h => disjoint_left.mp hdisjW12 hw h
                rw [hB₂W_eq] at hnot2
                exact mem_erase.mpr ⟨fun e => hnot2 (by simp [e]), mem_erase.mpr ⟨fun e => hnot2 (by simp [e]), hwW⟩⟩
              · intro hw; have hwW := (mem_erase.mp (mem_erase.mp hw).2).2
                rcases mem_union.mp (hWeq ▸ hwW) with h1 | h2
                · exact h1
                · exact (hB₂_no_W2 w hw (mem_inter.mp h2).1).elim
            have h01_not_M : ({x0, z1} : B) ∉ Pairs M := fun hP =>
              lin_disj_pair_triple hL hM hz1x0.symm hx0_B₂ hz1_B₂ hP
            have hP_Ssub1 : ((Pairs M).filter fun e => e ⊆ Ssub).card ≤ 1 := by
              have hsub : ((Pairs M).filter fun e => e ⊆ Ssub) ⊆ {{x, x0}} := fun e he => by
                obtain ⟨hePairs, heS⟩ := mem_filter.mp he
                by_cases hxe : x ∈ e
                · obtain ⟨w, hwx, hew⟩ := ends (pair2 hePairs) hxe
                  have hnotE : e ∉ E := fun hE => by
                    have hwY : w ∈ Y := mem_nb.mpr (hew ▸ hE)
                    rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using heS (by simp [hew])) with rfl | rfl | rfl
                    · exact hwx rfl
                    · exact hx0Y hwY
                    · exact (mem_sdiff.mp hz1W).2 (mem_insert_of_mem hwY)
                  have hA_in : e ∈ A.image Prod.fst := by by_contra h; exact hnotE (mem_sdiff.mpr ⟨hePairs, h⟩)
                  obtain ⟨q, hqA, hqe⟩ := mem_image.mp hA_in
                  have hqeq : q = px := Finset.card_le_one.mp (show (ai A x).card ≤ 1 by change ac A x ≤ 1; omega)
                    q (mem_filter.mpr ⟨hqA, hqe ▸ hxe⟩) px (mem_filter.mpr ⟨hpxA, hxpx⟩)
                  exact mem_singleton.mpr (hqe.symm.trans (hqeq ▸ (hw0x0 ▸ hpx_eq)))
                · exfalso
                  have hsub01 : e ⊆ ({x0, z1} : B) := fun w hw => by
                    rcases (show w = x ∨ w = x0 ∨ w = z1 by simpa [Ssub] using heS hw) with rfl | rfl | rfl
                    · exact (hxe hw).elim
                    · simp
                    · simp
                  exact h01_not_M ((eq_of_subset_of_card_le hsub01 (by rw [pair2 hePairs, card_pair hz1x0.symm])) ▸ hePairs)
              exact (card_le_card hsub).trans (card_singleton _).le
            have hPdisj0 : Pdisj.card = 0 := by have := hPdisj_bound hP_Ssub1; omega
            have hB₀W2_le1 : (B₀.1 ∩ W2).card ≤ 1 := by
              have hB₀₁_ne : B₀ ≠ B₁ := fun e => hc10.symm (hB₀_c.symm.trans ((congrArg c e).trans hB₁c))
              have hlin := QuadFrame.linear hL B₀.1 (QuadCore.subset hM (mem_filter.mp B₀.2).1)
                B₁.1 (QuadCore.subset hM (mem_filter.mp B₁.2).1) (fun e => hB₀₁_ne (Subtype.ext e))
              have hsub : B₀.1 ∩ W2 ⊆ B₀.1 ∩ B₁.1 := fun w hw =>
                mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_erase.mp (hB₁_eq_W2.symm ▸ (mem_inter.mp hw).2)).2⟩
              exact (card_le_card hsub).trans hlin
            have hB₀_sub : B₀.1 ⊆ (B₀.1 ∩ Y) ∪ (B₀.1 ∩ W2) := fun v hv => by
              by_cases hvY : v ∈ Y
              · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
              · have hvx : v ≠ x := fun e => hxB₀ (e ▸ hv)
                have hvx0 : v ≠ x0 := fun e => hx0_not_B₀ (e ▸ hv)
                have hvz1 : v ≠ z1 := fun e => hz1_not_B₀ (e ▸ hv)
                exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩⟩)
            have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2
            have hle3 := (card_le_card hB₀_sub).trans (card_union_le _ _)
            have hB₀Y2 : (B₀.1 ∩ Y).card = 2 := by omega
            have hB₀W2_1 : 1 ≤ (B₀.1 ∩ W2).card := by omega
            have hwstar : ∃ w ∈ W2, ({z1, w} : B) ∈ E := by
              by_contra hnone; push Not at hnone
              have hsub : nb E z1 ⊆ Y := fun v hv => by
                by_contra hvY
                have hvx : v ≠ x := fun e => by subst e; have h := mem_nb.mp hv; rw [pair_comm] at h; exact (mem_sdiff.mp hz1W).2 (mem_insert_of_mem (mem_nb.mpr h))
                have hvx0 : v ≠ x0 := fun e => h01E (by rw [pair_comm]; exact e ▸ mem_nb.mp hv)
                have hvz1 : v ≠ z1 := fun e => not_self_nb z1 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hv))).1)
                exact hnone v (mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩) (mem_nb.mp hv)
              obtain ⟨p1, hp1⟩ := card_pos.mp (show 0 < (pz z1).card by omega)
              obtain ⟨y1, hy1, z', hz'W, he1, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hp1).1
              have hy1_notE : y1 ∉ nb E z1 := fun h => by
                have hz'z1 : z' = z1 := by
                  have hz1m : z1 ∈ ({y1, z'} : B) := he1 ▸ (mem_filter.mp hp1).2
                  exact ((show z1 = y1 ∨ z1 = z' by simpa using hz1m).resolve_left (fun e => (mem_sdiff.mp hz1W).2 (mem_insert_of_mem (e ▸ hy1)))).symm
                exact (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨p1, (mem_filter.mp (mem_filter.mp hp1).1).1, by rw [he1, hz'z1, pair_comm]⟩)
              obtain ⟨y2, hy2⟩ := card_pos.mp (show 0 < (B₂.1 ∩ Y).card by omega)
              have hy2_notE : y2 ∉ nb E z1 := fun h =>
                lin_disj_pair_triple hL hM (by rintro rfl; exact (mem_sdiff.mp hz1W).2 (mem_insert_of_mem (mem_inter.mp hy2).2))
                  hz1_B₂ (mem_inter.mp hy2).1 (mem_sdiff.mp (mem_nb.mp h)).1
              have hy12 : y1 ≠ y2 := fun e => by
                have hz'z1 : z' = z1 := by
                  have hz1m : z1 ∈ ({y1, z'} : B) := he1 ▸ (mem_filter.mp hp1).2
                  exact ((show z1 = y1 ∨ z1 = z' by simpa using hz1m).resolve_left (fun e2 => (mem_sdiff.mp hz1W).2 (mem_insert_of_mem (e2 ▸ hy1)))).symm
                exact lin_disj_pair_triple hL hM (by rintro rfl; exact (mem_sdiff.mp hz1W).2 (mem_insert_of_mem hy1))
                  hz1_B₂ (e ▸ (mem_inter.mp hy2).1) (by rw [pair_comm, ← hz'z1, ← he1]; exact (hA.1 p1 (mem_filter.mp (mem_filter.mp hp1).1).1).1)
              have hsub2 : nb E z1 ⊆ (Y.erase y1).erase y2 := fun v hv =>
                mem_erase.mpr ⟨fun e => hy2_notE (e ▸ hv), mem_erase.mpr ⟨fun e => hy1_notE (e ▸ hv), hsub hv⟩⟩
              have hle := card_le_card hsub2
              rw [nb_card hrem2, card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, (mem_inter.mp hy2).2⟩), card_erase_of_mem hy1, hY7] at hle
              have := (hz_info z1 hz1Z).2.2.1; change rdeg M A z1 ≤ _ at hle; omega
            exact hkill_NY hPdisj0 hB₀Y2 hB₀W2_1 hwstar
          ·
            have hx_not_Np : x ∉ nb (Pairs M) x0 := fun h => by
              have hpx0 : ({x, x0} : B) ∈ Pairs M := by rw [pair_comm]; exact mem_nb.mp h
              have hnotE : ({x, x0} : B) ∉ E := fun hE => hx0Y (mem_nb.mpr hE)
              have hA_in : ({x, x0} : B) ∈ A.image Prod.fst := by by_contra h'; exact hnotE (mem_sdiff.mpr ⟨hpx0, h'⟩)
              obtain ⟨q, hqA, hqe⟩ := mem_image.mp hA_in
              have hqeq : q = px := Finset.card_le_one.mp (show (ai A x).card ≤ 1 by change ac A x ≤ 1; omega)
                q (mem_filter.mpr ⟨hqA, hqe ▸ by simp⟩) px (mem_filter.mpr ⟨hpxA, hxpx⟩)
              have hx0_in : x0 ∈ ({x, w0} : B) := hpx_eq ▸ hqeq ▸ hqe ▸ by simp
              rcases (show x0 = x ∨ x0 = w0 by simpa using hx0_in) with h1 | h2
              · exact hxx0 h1.symm
              · exact hz1x0 (hw0z1.symm.trans h2.symm)
            have hz1_not_Np : z1 ∉ nb (Pairs M) x0 := fun h => by
              have hp01 : ({x0, z1} : B) ∈ Pairs M := mem_nb.mp h
              have hA_in : ({x0, z1} : B) ∈ A.image Prod.fst := by by_contra h'; exact h01E (mem_sdiff.mpr ⟨hp01, h'⟩)
              obtain ⟨q, hqA, hqe⟩ := mem_image.mp hA_in
              have hq_ai : q ∈ ai A z1 := mem_filter.mpr ⟨hqA, hqe ▸ by simp⟩; rw [← heq1] at hq_ai
              rcases mem_insert.mp hq_ai with hq_eq | hqP
              · have hq1eq : q1 = px := by
                  by_contra hne
                  exact disjoint_left.mp ((hA.2 q1 hq1A px hpxA hne).2 (hq1c0.trans hpxc0.symm)) hz1q1 (show z1 ∈ px.1 by simp [hpx_eq, hw0z1])
                have hx0_in : x0 ∈ ({x, w0} : B) := hpx_eq ▸ hq1eq ▸ hq_eq ▸ hqe ▸ by simp
                rcases (show x0 = x ∨ x0 = w0 by simpa using hx0_in) with h1 | h2
                · exact hxx0 h1.symm
                · exact hz1x0 (hw0z1.symm.trans h2.symm)
              · obtain ⟨y, hy⟩ := (mem_filter.mp (mem_filter.mp hqP).1).2.2
                have hy01 : y ∈ ({x0, z1} : B) := hqe ▸ (mem_inter.mp hy).1
                rcases (show y = x0 ∨ y = z1 by simpa using hy01) with rfl | rfl
                · exact hx0Y (mem_inter.mp hy).2
                · exact (mem_sdiff.mp hz1W).2 (mem_insert_of_mem (mem_inter.mp hy).2)
            obtain ⟨T, hx0T, _⟩ := mem_tc.mp hc1_tc0
            have hNp9 : (nb (Pairs M) x0).card = 9 := by rw [nb_card (fun _ he => pair2 he)]; exact hx0_pd
            have hT_sub : T.1.erase x0 ⊆ (univ : B) \ insert x0 (nb (Pairs M) x0) := fun v hv => by
              obtain ⟨hvx0, hvT⟩ := mem_erase.mp hv
              refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
              rcases mem_insert.mp h with rfl | hvNp
              · exact hvx0 rfl
              · exact lin_disj_pair_triple hL hM hvx0.symm hx0T hvT (mem_nb.mp hvNp)
            have hTeq : T.1.erase x0 = (univ : B) \ insert x0 (nb (Pairs M) x0) := eq_of_subset_of_card_le hT_sub (by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
                card_insert_of_notMem (fun h => not_self_nb x0 h), hNp9, card_erase_of_mem hx0T]
              have := (mem_filter.mp T.2).2; omega)
            have hx_in_T : x ∈ T.1 := (mem_erase.mp (hTeq ▸ mem_sdiff.mpr ⟨mem_univ _, by simp [hxx0, hx_not_Np]⟩)).2
            have hz1_in_T : z1 ∈ T.1 := (mem_erase.mp (hTeq ▸ mem_sdiff.mpr ⟨mem_univ _, by simp [hz1x0, hz1_not_Np]⟩)).2
            exact lin_disj_pair_triple hL hM hxz1 hx_in_T hz1_in_T (hw0z1 ▸ hpx_eq ▸ (hA.1 px hpxA).1)
        ·
          push Not at hw0_in
          have hPdisj0 : Pdisj.card = 0 := by have := hPdisj_bound (hP_Ssub_le_of_w0 hw0_in); omega
          have hw0W2 : w0 ∈ W2 := mem_erase.mpr ⟨hw0_in.2, mem_erase.mpr ⟨hw0_in.1, hw0W⟩⟩
          have hB₀_sub : B₀.1 ⊆ (B₀.1 ∩ Y) ∪ (W2.erase w0) := fun v hv => by
            by_cases hvY : v ∈ Y
            · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
            · have hvx : v ≠ x := fun e => hxB₀ (e ▸ hv)
              have hvx0 : v ≠ x0 := fun e => hx0_not_B₀ (e ▸ hv)
              have hvz1 : v ≠ z1 := fun e => hz1_not_B₀ (e ▸ hv)
              have hvw0 : v ≠ w0 := fun e => hw0B₀ (e ▸ hv)
              exact mem_union_right _ (mem_erase.mpr ⟨hvw0, mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩⟩)
          have h3 : 3 ≤ B₀.1.card := (mem_filter.mp B₀.2).2
          have hle3 := (card_le_card hB₀_sub).trans (card_union_le _ _)
          rw [card_erase_of_mem hw0W2, hW2_card] at hle3
          have hB₀Y2 : (B₀.1 ∩ Y).card = 2 := by omega
          have hB₀W2_1 : 1 ≤ (B₀.1 ∩ W2).card := by
            have hsub2 : B₀.1 \ Y ⊆ B₀.1 ∩ W2 := fun v hv => by
              obtain ⟨hvB, hvY⟩ := mem_sdiff.mp hv
              exact mem_inter.mpr ⟨hvB, (mem_erase.mp ((mem_union.mp (hB₀_sub hvB)).resolve_left (fun h => hvY (mem_inter.mp h).2))).2⟩
            have hsp := card_sdiff_add_card_inter B₀.1 Y
            have := card_le_card hsub2; omega
          rw [hB₀Y2, show Nat.choose 2 2 = 1 by decide] at hmass_02
          have hB₂Y1 : (B₂.1 ∩ Y).card ≤ 1 := by
            by_contra! h; have := Nat.choose_le_choose 2 h; rw [show Nat.choose 2 2 = 1 by decide] at this; omega
          obtain ⟨hWeq, hdisjW12, hB₂W2⟩ := hW_cov_of_B2Y1 B₂ hB₂_er hB₂Y1
          have hB₂Y_eq1 : (B₂.1 ∩ Y).card = 1 := by
            have h3' : 3 ≤ B₂.1.card := (mem_filter.mp B₂.2).2
            have hdisj12 : Disjoint B₂.1 B₁.1 := disjoint_left.mpr fun v hv2 hv1 =>
              hc B₂ B₁ (mem_erase.mp hB₂_er).1 ⟨v, mem_inter.mpr ⟨hv2, hv1⟩⟩ (hB₂c.trans hB₁c.symm)
            have hB₂_sub : B₂.1 ⊆ (B₂.1 ∩ Y) ∪ (B₂.1 ∩ W) := fun v hv => by
              by_cases hvY : v ∈ Y; · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
              · have hvx : v ≠ x := fun e => disjoint_left.mp hdisj12 hv (e ▸ hxB₁)
                exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩)
            have hle := (card_le_card hB₂_sub).trans (card_union_le _ _)
            have hW_sp : (B₁.1.erase x).card + (B₂.1 ∩ W).card = 4 := by
              rw [← card_union_of_disjoint hdisjW12, ← hWeq, hW4]
            omega
          have hwstar : ∃ w ∈ W2, ({z1, w} : B) ∈ E := by
            obtain ⟨v1, hv1z1, hq1_eq⟩ := ends (pair2 (hA.1 q1 hq1A).1) hz1q1
            have hv1_not_x : v1 ≠ x := fun e => by
              have hpeq : q1 = px := by
                by_contra hne; exact disjoint_left.mp ((hA.2 q1 hq1A px hpxA hne).2 (hq1c0.trans hpxc0.symm)) (e ▸ by simp [hq1_eq]) hxpx
              have hz1m : z1 ∈ ({x, w0} : B) := hpx_eq ▸ hpeq ▸ hz1q1
              rcases (show z1 = x ∨ z1 = w0 by simpa using hz1m) with h1 | h2
              · exact hxz1 h1.symm
              · exact hw0_in.2 h2.symm
            have hv1_not_W2 : v1 ∉ W2 := fun hv1W2 => by
              by_cases hv1w0 : v1 = w0
              · have hpeq : q1 = px := by
                  by_contra hne
                  exact disjoint_left.mp ((hA.2 q1 hq1A px hpxA hne).2 (hq1c0.trans hpxc0.symm))
                    (show w0 ∈ q1.1 by simp [hq1_eq, hv1w0]) (show w0 ∈ px.1 by simp [hpx_eq])
                have hz1m : z1 ∈ ({x, w0} : B) := hpx_eq ▸ hpeq ▸ hz1q1
                rcases (show z1 = x ∨ z1 = w0 by simpa using hz1m) with h1 | h2
                · exact hxz1 h1.symm
                · exact hw0_in.2 h2.symm
              · have hv1_er : v1 ∈ W2.erase w0 := mem_erase.mpr ⟨hv1w0, hv1W2⟩
                have hW2er1 : (W2.erase w0).card = 1 := by rw [card_erase_of_mem hw0W2, hW2_card]
                obtain ⟨w_b0, hw_b0⟩ := card_pos.mp hB₀W2_1
                have hw_b0_er : w_b0 ∈ W2.erase w0 := mem_erase.mpr ⟨fun e => hw0B₀ (e ▸ (mem_inter.mp hw_b0).1), (mem_inter.mp hw_b0).2⟩
                have hv1_eq : v1 = w_b0 := Finset.card_le_one.mp hW2er1.le v1 hv1_er w_b0 hw_b0_er
                exact disjoint_left.mp ((hA.1 q1 hq1A).2 B₀ (hB₀_c.trans hq1c0.symm)) (hv1_eq ▸ (mem_inter.mp hw_b0).1) (by simp [hq1_eq])
            have hv1_or : v1 ∈ Y ∨ v1 = x0 := by
              by_cases hv1Y : v1 ∈ Y; · exact Or.inl hv1Y
              · right; by_contra hv1x0
                exact hv1_not_W2 (mem_erase.mpr ⟨hv1z1, mem_erase.mpr ⟨hv1x0, mem_sdiff.mpr ⟨mem_univ _, by simp [hv1_not_x, hv1Y]⟩⟩⟩)
            by_contra hnone; push Not at hnone
            have hsubE : nb E z1 ⊆ Y := fun v hv => by
              by_contra hvY
              have hvx : v ≠ x := fun e => by subst e; have h := mem_nb.mp hv; rw [pair_comm] at h; exact (mem_sdiff.mp hz1W).2 (mem_insert_of_mem (mem_nb.mpr h))
              have hvx0 : v ≠ x0 := fun e => h01E (by rw [pair_comm]; exact e ▸ mem_nb.mp hv)
              have hvz1 : v ≠ z1 := fun e => not_self_nb z1 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hv))).1)
              exact hnone v (mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩) (mem_nb.mp hv)
            obtain ⟨p1, hp1⟩ := card_pos.mp (show 0 < (pz z1).card by omega)
            obtain ⟨y1, hy1, z', hz'W, he1, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hp1).1
            have hz'z1 : z' = z1 := by
              have hz1m : z1 ∈ ({y1, z'} : B) := he1 ▸ (mem_filter.mp hp1).2
              exact ((show z1 = y1 ∨ z1 = z' by simpa using hz1m).resolve_left (fun e => (mem_sdiff.mp hz1W).2 (mem_insert_of_mem (e ▸ hy1)))).symm
            have hy1_notE : y1 ∉ nb E z1 := fun h =>
              (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨p1, (mem_filter.mp (mem_filter.mp hp1).1).1, by rw [he1, hz'z1, pair_comm]⟩)
            rcases hv1_or with hv1Y | hv1x0
            · have hv1_notE : v1 ∉ nb E z1 := fun h =>
                (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨q1, hq1A, hq1_eq⟩)
              have hy1v1 : y1 ≠ v1 := fun e => by
                have hne : q1 ≠ p1 := fun e2 => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hp1).1).2.1).2 (e2 ▸ hq1c0 ▸ hc0U)
                exact (hA.2 q1 hq1A p1 (mem_filter.mp (mem_filter.mp hp1).1).1 hne).1 (hq1_eq.trans (by rw [he1, hz'z1, e, pair_comm]))
              have hsub2 : nb E z1 ⊆ (Y.erase y1).erase v1 := fun v hv =>
                mem_erase.mpr ⟨fun e => hv1_notE (e ▸ hv), mem_erase.mpr ⟨fun e => hy1_notE (e ▸ hv), hsubE hv⟩⟩
              have hle := card_le_card hsub2
              rw [nb_card hrem2, card_erase_of_mem (mem_erase.mpr ⟨hy1v1.symm, hv1Y⟩), card_erase_of_mem hy1, hY7] at hle
              have := (hz_info z1 hz1Z).2.2.1; change rdeg M A z1 ≤ _ at hle; omega
            ·
              have h01M : ({x0, z1} : B) ∈ Pairs M := by rw [pair_comm, ← hv1x0, ← hq1_eq]; exact (hA.1 q1 hq1A).1
              by_cases hz1_B₂ : z1 ∈ B₂.1
              · obtain ⟨y2, hy2⟩ := card_pos.mp (show 0 < (B₂.1 ∩ Y).card by omega)
                have hy2_notE : y2 ∉ nb E z1 := fun h =>
                  lin_disj_pair_triple hL hM (by rintro rfl; exact (mem_sdiff.mp hz1W).2 (mem_insert_of_mem (mem_inter.mp hy2).2))
                    hz1_B₂ (mem_inter.mp hy2).1 (mem_sdiff.mp (mem_nb.mp h)).1
                have hy12 : y1 ≠ y2 := fun e =>
                  lin_disj_pair_triple hL hM (by rintro rfl; exact (mem_sdiff.mp hz1W).2 (mem_insert_of_mem hy1))
                    hz1_B₂ (e ▸ (mem_inter.mp hy2).1) (by rw [pair_comm, ← hz'z1, ← he1]; exact (hA.1 p1 (mem_filter.mp (mem_filter.mp hp1).1).1).1)
                have hsub2 : nb E z1 ⊆ (Y.erase y1).erase y2 := fun v hv =>
                  mem_erase.mpr ⟨fun e => hy2_notE (e ▸ hv), mem_erase.mpr ⟨fun e => hy1_notE (e ▸ hv), hsubE hv⟩⟩
                have hle := card_le_card hsub2
                rw [nb_card hrem2, card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, (mem_inter.mp hy2).2⟩), card_erase_of_mem hy1, hY7] at hle
                have := (hz_info z1 hz1Z).2.2.1; change rdeg M A z1 ≤ _ at hle; omega
              ·
                have hz1_B₁ : z1 ∈ B₁.1 := (mem_erase.mp ((mem_union.mp (hWeq ▸ hz1W)).resolve_right (fun h => hz1_B₂ (mem_inter.mp h).1))).2
                have hx0_B₂ : x0 ∈ B₂.1 := (mem_inter.mp ((mem_union.mp (hWeq ▸ hx0W)).resolve_left (fun h =>
                  lin_disj_pair_triple hL hM hz1x0.symm (mem_erase.mp h).2 hz1_B₁ h01M))).1
                obtain ⟨w_p, hw_p⟩ := card_pos.mp (show 0 < ((B₂.1 ∩ W).erase x0).card by rw [card_erase_of_mem (mem_inter.mpr ⟨hx0_B₂, hx0W⟩)]; omega)
                have hwp_ne_x0 := (mem_erase.mp hw_p).1
                have hwp_B₂ := (mem_inter.mp (mem_erase.mp hw_p).2).1
                have hwp_W := (mem_inter.mp (mem_erase.mp hw_p).2).2
                have hwp_ne_z1 : w_p ≠ z1 := fun e => hz1_B₂ (e ▸ hwp_B₂)
                have hwp_notE : ({x0, w_p} : B) ∉ E := fun hE =>
                  lin_disj_pair_triple hL hM hwp_ne_x0.symm hx0_B₂ hwp_B₂ (mem_sdiff.mp hE).1
                have h5x0 : 5 ≤ (nb E x0 ∩ Y).card := by
                  have hsub : nb E x0 ⊆ (nb E x0 ∩ Y) ∪ (W2.erase w_p) := fun v hv => by
                    by_cases hvY : v ∈ Y; · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvY⟩)
                    · have hvx : v ≠ x := fun e => by subst e; have h := mem_nb.mp hv; rw [pair_comm] at h; exact hx0Y (mem_nb.mpr h)
                      have hvx0 : v ≠ x0 := fun e => not_self_nb x0 (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (e ▸ hv))).1)
                      have hvz1 : v ≠ z1 := fun e => h01E (e ▸ mem_nb.mp hv)
                      have hvwp : v ≠ w_p := fun e => hwp_notE (e ▸ mem_nb.mp hv)
                      exact mem_union_right _ (mem_erase.mpr ⟨hvwp, mem_erase.mpr ⟨hvz1, mem_erase.mpr ⟨hvx0, mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩⟩⟩⟩)
                  have hle := (card_le_card hsub).trans (card_union_le _ _)
                  rw [nb_card hrem2, card_erase_of_mem (mem_erase.mpr ⟨hwp_ne_z1, mem_erase.mpr ⟨hwp_ne_x0, hwp_W⟩⟩), hW2_card] at hle
                  have := (hz_info x0 hx0Z).2.2.1; change rdeg M A x0 ≤ _ at hle; omega
                let PY0 := (pz x0).biUnion fun p => p.1 ∩ Y
                have hPY0_card : PY0.card = 2 := by
                  have h1 : ∀ p ∈ pz x0, (p.1 ∩ Y).card = 1 := fun p hp => by
                    obtain ⟨y, hy, z, hzW, he, _⟩ := block_of_P_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl (mem_filter.mp hp).1
                    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
                    have : p.1 ∩ Y = {y} := by
                      ext v; simp only [mem_inter, mem_singleton, he, mem_insert]
                      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun e => hzY' (e ▸ h2)), fun h => by subst h; exact ⟨Or.inl rfl, hy⟩⟩
                    rw [this, card_singleton]
                  rw [card_biUnion (fun p1 hp1 p2 hp2 hne => by
                    change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
                    have hx0p1 := (mem_filter.mp hp1).2; have hx0p2 := (mem_filter.mp hp2).2
                    have hp1e : p1.1 = {x0, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = x0 ∨ v = y by simpa using hv) with rfl | rfl; exact hx0p1; exact (mem_inter.mp hy1).1)
                      (by rw [card_pair (by rintro rfl; exact hx0Y (mem_inter.mp hy1).2), pair2 (hA.1 p1 (mem_filter.mp (mem_filter.mp hp1).1).1).1])).symm
                    have hp2e : p2.1 = {x0, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = x0 ∨ v = y by simpa using hv) with rfl | rfl; exact hx0p2; exact (mem_inter.mp hy2).1)
                      (by rw [card_pair (by rintro rfl; exact hx0Y (mem_inter.mp hy2).2), pair2 (hA.1 p2 (mem_filter.mp (mem_filter.mp hp2).1).1).1])).symm
                    exact (hA.2 p1 (mem_filter.mp (mem_filter.mp hp1).1).1 p2 (mem_filter.mp (mem_filter.mp hp2).1).1 hne).1 (hp1e.trans hp2e.symm))]
                  calc ∑ p ∈ pz x0, (p.1 ∩ Y).card = ∑ _p ∈ pz x0, 1 := sum_congr rfl h1
                    _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hpz0_2]
                have hdisj_EP : Disjoint (nb E x0 ∩ Y) PY0 := disjoint_left.mpr fun y hyE hyP => by
                  obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp hyP
                  have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
                  have hpe : p.1 = {x0, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = x0 ∨ v = y by simpa using hv) with rfl | rfl; exact (mem_filter.mp hp).2; exact (mem_inter.mp hyp).1)
                    (by rw [card_pair (by rintro rfl; exact hx0Y (mem_inter.mp hyp).2), pair2 (hA.1 p hpA).1])).symm
                  exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hyE).1)).2 (mem_image.mpr ⟨p, hpA, hpe⟩)
                have hdisj_B2 : Disjoint ((nb E x0 ∩ Y) ∪ PY0) (B₂.1 ∩ Y) := disjoint_left.mpr fun y hy1 hy2 => by
                  have hyx0 : y ≠ x0 := fun e => hx0Y (e ▸ (mem_inter.mp hy2).2)
                  rcases mem_union.mp hy1 with hE | hP
                  · exact lin_disj_pair_triple hL hM hyx0.symm hx0_B₂ (mem_inter.mp hy2).1 (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hE).1)).1
                  · obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp hP
                    have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
                    have hpe : p.1 = {x0, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = x0 ∨ v = y by simpa using hv) with rfl | rfl; exact (mem_filter.mp hp).2; exact (mem_inter.mp hyp).1)
                      (by rw [card_pair hyx0.symm, pair2 (hA.1 p hpA).1])).symm
                    exact lin_disj_pair_triple hL hM hyx0.symm hx0_B₂ (mem_inter.mp hy2).1 (hpe ▸ (hA.1 p hpA).1)
                have hsubY : ((nb E x0 ∩ Y) ∪ PY0) ∪ (B₂.1 ∩ Y) ⊆ Y := union_subset (union_subset inter_subset_right
                  (by intro y hy; obtain ⟨_, _, h⟩ := mem_biUnion.mp hy; exact (mem_inter.mp h).2)) inter_subset_right
                have hle := card_le_card hsubY
                rw [card_union_of_disjoint hdisj_B2, card_union_of_disjoint hdisj_EP, hPY0_card, hB₂Y_eq1, hY7] at hle
                omega
          exact hkill_NY hPdisj0 hB₀Y2 hB₀W2_1 hwstar

private abbrev PairedSix (M : S) : Prop :=
  ∃ c : Paint M 6, Proper c ∧ ∀ i : I, csz c i ≤ 2

lemma rdeg_le_six_ne_nonpaired {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x0 : V} (hx0_pd : pd M x0 = 9) (huniq : ∀ v, v ≠ x0 → pd M v ≤ 8)
    (hnp : ¬ PairedSix M)
    {c : Paint M 6} (hc : Proper c)
    (hbal : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    (hcsz3 : ∀ i : I, csz c i ≤ 3)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D) :
    ∀ v : V, v ≠ x0 → rdeg M A v ≤ 6 := by
  have hex3 : ∃ i : I, 3 ≤ csz c i := by
    by_contra! hle2
    exact hnp ⟨c, hc, fun i => by have := hle2 i; omega⟩
  obtain ⟨i3, hi3⟩ := hex3
  have hpos : ∀ i : I, 1 ≤ csz c i := csz_pos_of_exists_ge2 hc hbal (i₀ := i3) (by omega)
  intro x hxx0
  have hle7 : rdeg M A x ≤ 7 :=
    rdeg_le_seven_all_gen hL hM hx0_pd huniq hc hpos hA hmin x
  by_contra! hgt6
  have hrx7 : rdeg M A x = 7 := by omega
  have hux2 : (used c A x).card = 2 :=
    used_eq_two_of_rdeg7_ne hL hM hx0_pd huniq hc hpos hA hmin hxx0 hrx7
  have hF4 : ((univ : Finset I) \ used c A x).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux2]
  have hPle6 : (A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).card ≤ 6 := by
    by_contra! h7
    exact no_rdeg7_of_P_ge7_or_Z4 hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hF4 (Or.inl h7)
  have hZle3 : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x).card ≤ 3 := by
    by_contra! h4
    have hZsubW : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
        (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x) ⊆
        (univ : B) \ insert x (nb (remaining M A) x) := by
      intro v hv
      obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp hv
      obtain ⟨hpA, hpF, _⟩ := mem_filter.mp hp
      obtain ⟨hvp1, hvY⟩ := mem_sdiff.mp hvp
      have hvx : v ≠ x := fun e => (mem_sdiff.mp hpF).2 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, e ▸ hvp1, rfl⟩))
      exact mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
    have hZle4 : ((A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
        (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x).card ≤ 4 := by
      have hle := card_le_card hZsubW
      have hxY : x ∉ nb (remaining M A) x := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
      have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem hxY, nb_card hrem2] at hle
      change _ ≤ 12 - (rdeg M A x + 1) at hle; omega
    exact no_rdeg7_of_P_ge7_or_Z4 hL hM hx0_pd huniq hc hA hmin hxx0 hrx7 Subset.rfl hF4 (Or.inr (by omega))
  have hx0Y : x0 ∉ nb (remaining M A) x :=
    x0_not_mem_Y_of_rdeg7_ne hM hx0_pd huniq hc hA hmin hxx0 hrx7 hux2 hZle3 hPle6
  have htc2 : ∀ i ∈ tc c x, 2 ≤ csz c i :=
    tc_csz_ge_two_of_rdeg7_ne hL hM hx0_pd huniq hc hbal hpos hcsz3 hA hmin hxx0 hrx7 hux2 hPle6
  let Z := (A.filter fun p => p.2 ∈ (univ : Finset I) \ used c A x ∧
      (p.1 ∩ nb (remaining M A) x).Nonempty).biUnion fun p => p.1 \ nb (remaining M A) x
  by_cases hx0Z : x0 ∈ Z
  · rcases (show Z.card = 1 ∨ Z.card = 2 ∨ Z.card = 3 by
      have hposZ : 1 ≤ Z.card := card_pos.mpr ⟨x0, hx0Z⟩; change Z.card ≤ 3 at hZle3; omega) with hZ1 | hZ2 | hZ3
    · exact no_rdeg7_ne_Z1 hL hM hx0_pd huniq hc hbal hpos hcsz3 hA hmin hxx0 hrx7 hux2 htc2 hx0Y hZ1
    · have hZer1 : (Z.erase x0).card = 1 := by rw [card_erase_of_mem hx0Z, hZ2]
      obtain ⟨z1, hZerEq⟩ := card_eq_one.mp hZer1
      have hz1Z : z1 ∈ Z := (mem_erase.mp (hZerEq ▸ mem_singleton_self z1)).2
      have hz1x0 : z1 ≠ x0 := (mem_erase.mp (hZerEq ▸ mem_singleton_self z1)).1
      have hZeq : Z = {x0, z1} := by
        ext v; constructor
        · intro hv; by_cases h : v = x0; · simp [h]
          · have : v ∈ Z.erase x0 := mem_erase.mpr ⟨h, hv⟩
            rw [hZerEq] at this; simp [mem_singleton.mp this]
        · intro hv; rcases (show v = x0 ∨ v = z1 by simpa using hv) with rfl | rfl; exact hx0Z; exact hz1Z
      by_cases hUex1 : ∃ c0 ∈ used c A x, csz c c0 = 1
      · exact no_rdeg7_ne_Z2_csz1 hL hM hx0_pd huniq hc hbal hpos hcsz3 hA hmin hxx0 hrx7 hux2 htc2 hUex1 hx0Y hz1x0 hZeq
      · push Not at hUex1
        have hUge2 : ∀ i ∈ used c A x, 2 ≤ csz c i := fun i hi => by have := hpos i; have := hUex1 i hi; omega
        exact no_rdeg7_ne_Z2_ge2 hL hM hx0_pd huniq hc hpos hA hmin hxx0 hrx7 hux2 hUge2 hx0Y hz1x0 hZeq
    · exact no_rdeg7_ne_Z3_with_x0 hL hM hx0_pd huniq hc hbal hpos hcsz3 hA hmin hxx0 hrx7 hux2 hPle6 htc2 hx0Y hx0Z hZ3
  · exact no_rdeg7_ne_no_x0_in_Z hL hM hx0_pd huniq hc hpos hA hmin hxx0 hrx7 hux2 htc2 hx0Y hx0Z hZle3

lemma rdeg_le_six_ne_nonpaired_export :
    ∀ (L M : Space), QuadFrame L → QuadCore L M →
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
    ∀ v : Point, v ≠ x0 → (((M.filter fun e => e.card = 2) \ A.image Prod.fst).filter fun e => v ∈ e).card ≤ 6 := by
  intro L M hL hM x0 hx0 huniq hnp c hc hbal hcsz3 A hA hmin v hvx0
  have hpd_eq : ∀ u : V, pd M u = pairDegree M u := fun u => by
    simp only [pd, PairDegree, Pairs, pairDegree, filter_filter]
  have hx0' : pd M x0 = 9 := (hpd_eq x0).trans hx0
  have huniq' : ∀ u : V, u ≠ x0 → pd M u ≤ 8 := fun u hu => (hpd_eq u).symm ▸ huniq u hu
  exact rdeg_le_six_ne_nonpaired hL hM hx0' huniq' hnp hc hbal hcsz3 hA hmin v hvx0

end E19H4H3H2NonPaired6

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 :=
  E19H4H3H2NonPaired6.rdeg_le_six_ne_nonpaired_export

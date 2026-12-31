import OMAReductions.R_mse_23945_c2_R1
-- Credit: @Qwert-ly

/-!
# Reconstruction at end vertices

Rooted tree codes and the leaf cards settle trees and determine the
multiset of trees attached to the core. Counting proper patterns through
the core settles the unicyclic case and restricts the core automorphisms
when several sites have attachments.

For one leaf, aligning the support cards gives two possible locations in
a common graph. Pinned subgraph counts, separators, and the permutations
of the support cards exclude the cases proved in the lemmas below.

The first two statements at the end describe the remaining single-site
and multiple-site cases. The third isolates the two-terminal argument
for a degree-three support when deleting the leaf leaves a two-connected
graph. In that setting the first statement only needs the case of a
triangle of degree-three vertices with connected exterior.
-/

namespace OMA.R_mse_23945_c2_R1_H1_R1
noncomputable section
namespace LeafRec

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
open scoped Classical

/-! ## Rooted trees and their terminal vertices -/

section
open Multiset

/-! Unordered rooted trees. The numerical tags are only used to implement the
recursion on a multiset of smaller trees. -/

private def tag (s : Multiset ℕ) : ℕ := Nat.pair s.sum (Encodable.encode s) + 1

private lemma tag_inj : Function.Injective tag := by
  intro s t h
  exact Encodable.encode_injective (Nat.pair_eq_pair.mp (Nat.succ.inj h)).2

private inductive TreeTag : ℕ → Prop where
  | node (s : Multiset ℕ) (h : ∀ a ∈ s, TreeTag a) : TreeTag (tag s)

private abbrev T := {a : ℕ // TreeTag a}

private def node (s : Multiset T) : T :=
  ⟨tag (s.map Subtype.val), .node _ (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_map.mp ha
    exact b.property)⟩

private lemma node_inj : Function.Injective node := by
  intro s t h
  exact Multiset.map_injective Subtype.val_injective (tag_inj (congrArg Subtype.val h))

private lemma node_surj : Function.Surjective node := by
  rintro ⟨n, h⟩
  cases h with
  | node s h =>
    refine ⟨s.attach.map (fun a => (⟨a.1, h _ a.2⟩ : T)), Subtype.ext ?_⟩
    change tag _ = tag s
    rw [map_map]
    exact congrArg tag s.attach_map_val

private def kids (t : T) : Multiset T := (node_surj t).choose

@[simp] private lemma node_kids (t : T) : node (kids t) = t := (node_surj t).choose_spec
@[simp] private lemma kids_node (s : Multiset T) : kids (node s) = s := node_inj (node_kids _)
private lemma kids_inj : Function.Injective kids := Function.LeftInverse.injective node_kids

private lemma tag_lt {t u : T} (h : u ∈ kids t) : u.val < t.val := by
  obtain ⟨s, rfl⟩ := node_surj t
  rw [kids_node] at h
  exact Nat.lt_succ_of_le ((Multiset.le_sum_of_mem (mem_map.mpr ⟨u, h, rfl⟩ :
    u.val ∈ s.map Subtype.val)).trans (Nat.left_le_pair _ _))

private def mass (t : T) : ℕ := ((kids t).attach.map (fun a => mass a.val)).sum + 1
termination_by t.val
decreasing_by exact tag_lt (by exact Subtype.property _)

private def tips (t : T) : ℕ :=
  if kids t = 0 then 1 else ((kids t).attach.map (fun a => tips a.val)).sum
termination_by t.val
decreasing_by exact tag_lt (by exact Subtype.property _)

private lemma mass_eq (t : T) : mass t = ((kids t).map mass).sum + 1 := by
  rw [mass]
  conv => rhs; rw [← (kids t).attach_map_val, map_map]
  rfl

private lemma tips_eq (t : T) : tips t = if kids t = 0 then 1 else ((kids t).map tips).sum := by
  rw [tips]
  have h := congrArg (Multiset.map tips) (kids t).attach_map_val
  rw [map_map] at h
  rw [← h]
  rfl

private def tip := node 0
private def put (a b : T) := node (b ::ₘ kids a)
private def up (b : T) := put tip b

@[simp] private lemma kids_tip : kids tip = 0 := kids_node _
@[simp] private lemma kids_put (a b : T) : kids (put a b) = b ::ₘ kids a := kids_node _
@[simp] private lemma kids_up (a : T) : kids (up a) = {a} := by simp [up]
@[simp] private lemma mass_tip : mass tip = 1 := by rw [mass_eq]; simp
@[simp] private lemma tips_tip : tips tip = 1 := by rw [tips_eq]; simp
@[simp] private lemma mass_put (a b : T) : mass (put a b) = mass a + mass b := by
  rw [mass_eq, kids_put, map_cons, sum_cons, mass_eq a]
  omega
@[simp] private lemma mass_up (a : T) : mass (up a) = mass a + 1 := by
  rw [up, mass_put, mass_tip, add_comm]
private lemma tips_put (a b : T) : tips (put a b) = (if a = tip then 0 else tips a) + tips b := by
  rw [tips_eq, kids_put, if_neg cons_ne_zero, map_cons, sum_cons, tips_eq a]
  by_cases h : a = tip
  · simp [h]
  · have hn : kids a ≠ 0 := fun he => h (kids_inj (he.trans kids_tip.symm))
    simp [h, hn, add_comm]
@[simp] private lemma tips_up (a : T) : tips (up a) = tips a := by simp [up, tips_put]
private lemma mass_pos (a : T) : 0 < mass a := by rw [mass_eq]; omega
private lemma child_lt {a b : T} (h : b ∈ kids a) : mass b < mass a := by
  rw [mass_eq a]
  exact Nat.lt_succ_of_le (Multiset.le_sum_of_mem (mem_map.mpr ⟨b,h,rfl⟩))

private lemma put_eq {a b c d : T} (h : put a b = put c d) :
    (a = c ∧ b = d) ∨ ∃ e, a = put e d ∧ c = put e b := by
  have h' := congrArg kids h
  rw [kids_put, kids_put] at h'
  by_cases hd : b = d
  · subst d
    exact Or.inl ⟨kids_inj ((cons_inj_right _).mp h'), rfl⟩
  have hb : b ∈ kids c := (mem_cons.mp (h' ▸ mem_cons_self b (kids a) :
    b ∈ d ::ₘ kids c)).resolve_left hd
  refine Or.inr ⟨node ((kids c).erase b), kids_inj ?_, kids_inj ?_⟩
  · rw [kids_put, kids_node]
    apply (cons_inj_right b).mp
    rw [h', cons_swap, cons_erase hb]
  · rw [kids_put, kids_node, cons_erase hb]

private lemma put_inj {a b c : T} (h : put a b = put a c) : b = c := by
  simpa using congrArg kids h

private lemma up_inj : Function.Injective up := fun _ _ h => put_inj h

private lemma put_swap (a b c : T) : put (put a b) c = put (put a c) b := by
  apply kids_inj
  simp only [kids_put, cons_swap b c]

private lemma put_ne (a b : T) : put a b ≠ tip := by
  intro h
  have h' := congrArg mass h
  rw [mass_put, mass_tip] at h'
  have := mass_pos a
  have := mass_pos b
  omega

@[simp] private lemma up_ne (a : T) : up a ≠ tip := put_ne _ _

private lemma from_child {a b : T} (h : b ∈ kids a) : ∃ c, a = put c b :=
  ⟨node ((kids a).erase b), kids_inj (by rw [kids_put, kids_node, cons_erase h])⟩

private lemma decomp (a : T) : a = tip ∨ ∃ c b, a = put c b := by
  by_cases h : ∃ b, b ∈ kids a
  · obtain ⟨b,hb⟩ := h
    obtain ⟨c,hc⟩ := from_child hb
    exact .inr ⟨c,b,hc⟩
  · left
    apply kids_inj
    rw [kids_tip, eq_zero_iff_forall_notMem]
    exact not_exists.mp h

private lemma mass_one {a : T} (h : mass a = 1) : a = tip := by
  rcases decomp a with h' | ⟨b,c,rfl⟩
  · exact h'
  rw [mass_put] at h
  have := mass_pos b
  have := mass_pos c
  omega

private lemma mass_gt {a : T} (h : a ≠ tip) : 1 < mass a := by
  have := mass_pos a
  exact lt_of_le_of_ne this (Ne.symm (mt mass_one h))

end

/-! ## Deleting a non-root leaf from an unordered rooted tree -/

section
open Multiset

/-- Delete a terminal vertex different from the root. -/
private inductive Trim : T → T → Prop where
  | last (a : T) : Trim (put a tip) a
  | descend (a : T) {b c : T} (h : Trim b c) : Trim (put a b) (put a c)

variable {a b c d e x y z : T}

private lemma Trim.order {a b : T} (h : Trim a b) : LeafRec.mass a = LeafRec.mass b + 1 := by
  induction h with
  | last => simp
  | descend _ _ ih => simp [ih, add_assoc]

private lemma Trim.ne (h : Trim a b) : a ≠ tip := by
  intro he
  have := h.order
  rw [he,mass_tip] at this
  have := mass_pos b
  omega

private lemma Trim.side (b : T) (h : Trim a c) : Trim (put a b) (put c b) := by
  cases h with
  | last x =>
    rw [put_swap]
    exact .last _
  | @descend x y z ht =>
    rw [put_swap, put_swap x z]
    exact .descend _ ht

private lemma exists_trim (ha : a ≠ tip) : ∃ c, Trim a c := by
  induction a using (measure mass).wf.induction with
  | h a ih =>
    rcases decomp a with h | ⟨c,b,rfl⟩
    · exact (ha h).elim
    by_cases hb : b = tip
    · subst b
      exact ⟨_,.last _⟩
    obtain ⟨d,hd⟩ := ih b (show mass b < mass (put c b) by
      rw [mass_put]
      have := mass_pos c
      omega) hb
    exact ⟨_,.descend c hd⟩

private lemma trim_put (h : Trim (put a b) c) :
    (b = tip ∧ c = a) ∨ (∃ b', Trim b b' ∧ c = put a b') ∨
    (∃ a', Trim a a' ∧ c = put a' b) := by
  generalize he : put a b = t at h
  cases h with
  | last d =>
    rcases put_eq he with ⟨rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inr ⟨_, .last _,rfl⟩)
  | @descend d x y ht =>
    rcases put_eq he with ⟨rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · exact .inr (.inl ⟨_,ht,rfl⟩)
    · exact .inr (.inr ⟨_,.descend e ht,put_swap _ _ _⟩)

private lemma trim_up (h : Trim (up a) b) : (a = tip ∧ b = tip) ∨
    (∃ a', Trim a a' ∧ b = up a') := by
  rcases trim_put h with h' | h' | ⟨_,h',_⟩
  · exact .inl h'
  · exact .inr h'
  · exact (h'.ne rfl).elim

private lemma Trim.count_le (h : Trim a b) (x : T) :
    count x (kids a) ≤ count x (kids b) + 1 := by
  cases h with
  | last => simp only [kids_put,count_cons]; split <;> omega
  | descend =>
    simp only [kids_put,count_cons]
    split_ifs <;> omega

private lemma Trim.source (h : Trim a b) (hx : x ∈ kids b) :
    x ∈ kids a ∨ ∃ z ∈ kids a, mass x < mass z := by
  cases h with
  | last => exact .inl (by simp [hx])
  | @descend c d e he =>
    rw [kids_put, mem_cons] at hx
    rcases hx with rfl | hx
    · exact .inr ⟨_,by rw [kids_put]; exact mem_cons_self _ _,by rw [he.order]; omega⟩
    · exact .inl (by simp [hx])

private def SameTrim (a b : T) : Prop := ∀ c, Trim a c ↔ Trim b c

private lemma SameTrim.symm (h : SameTrim a b) : SameTrim b a := fun c => (h c).symm

private lemma SameTrim.count_le (h : SameTrim (put a x) (put b x)) :
    count x (kids b) ≤ count x (kids a) := by
  by_cases hx : x = tip
  · subst x
    have h' := ((h a).mp (.last _)).count_le tip
    simpa using h'
  obtain ⟨y,hy⟩ := exists_trim hx
  have h' := ((h _).mp (.descend a hy)).count_le x
  have hn : x ≠ y := by
    intro he
    have := hy.order
    rw [he] at this
    omega
  simpa [hn] using h'

private lemma Trim.at_child (ht : Trim (put a x) c) (hc : count x (kids c) = count x (kids a)) :
    (x = tip ∧ c = a) ∨ (∃ y, Trim x y ∧ c = put a y) := by
  generalize he : put a x = r at ht
  have h := congrArg (fun t => count x (kids t)) he
  cases ht with
  | last d =>
    by_cases hx : x = tip
    · subst x
      exact .inl ⟨rfl, kids_inj ((cons_inj_right tip).mp
        (by simpa only [kids_put] using congrArg kids he.symm))⟩
    simp [hx] at h
    omega
  | @descend d u v huv =>
    have hx : x = u := by
      by_contra hn
      simp [hn] at h hc
      rw [count_cons] at hc
      split at hc <;> omega
    subst u
    have ha := kids_inj ((cons_inj_right x).mp
      (show x ::ₘ kids d = x ::ₘ kids a by simpa only [kids_put] using congrArg kids he.symm))
    subst d
    exact .inr ⟨_,huv,rfl⟩

private lemma SameTrim.exchange (h : SameTrim (put a x) (put b x)) (hy : Trim x y) :
    ∃ z, Trim x z ∧ put a y = put b z := by
  have hc := le_antisymm h.count_le h.symm.count_le
  have hn : x ≠ y := by
    intro he'
    have := hy.order
    rw [he'] at this
    omega
  exact (Trim.at_child ((h _).mp (.descend a hy)) (by simp [hn, hc])).resolve_left
    (fun he => hy.ne he.1)

private lemma SameTrim.branch_le (h : SameTrim (put a x) (put b x)) (hx : x ≠ tip) :
    kids a ≤ kids b := by
  rw [le_iff_count]
  intro y
  by_cases hxy : Trim x y
  · obtain ⟨z,_,he⟩ := h.exchange hxy
    have e := congrArg (fun t => count y (kids t)) he
    simp at e
    rw [count_cons] at e
    split at e <;> omega
  obtain ⟨w,hw⟩ := exists_trim hx
  obtain ⟨z,hz,he⟩ := h.exchange hw
  have hn : y ≠ z := fun he => hxy (he.symm ▸ hz)
  have e := congrArg (fun t => count y (kids t)) he
  simp only [kids_put,count_cons,if_neg hn] at e
  split at e <;> omega

private lemma SameTrim.common (h : SameTrim (put a x) (put b x)) : a = b := by
  by_cases hx : x = tip
  · subst x
    have hc := le_antisymm h.symm.count_le h.count_le
    rcases Trim.at_child ((h a).mp (.last _)) hc with ⟨_,he⟩ | ⟨_,ht,_⟩
    · exact he
    · exact (ht.ne rfl).elim
  exact kids_inj (le_antisymm (h.branch_le hx) (h.symm.branch_le hx))

private lemma mass_two {a : T} (h : mass a = 2) : a = up tip := by
  rcases decomp a with rfl | ⟨c,b,rfl⟩
  · rw [mass_tip] at h
    omega
  rw [mass_put] at h
  have := mass_pos c
  have := mass_pos b
  rw [mass_one (a := c) (by omega), mass_one (a := b) (by omega)]
  rfl

private lemma put_eq_up (h : put a b = up c) : a = tip ∧ b = c := by
  rcases put_eq h with h' | ⟨d,_,he⟩
  · exact h'
  · exact (put_ne _ _ he.symm).elim

private lemma trim_up_put (h : Trim (up a) (put b c)) : b = tip := by
  rcases trim_up h with ⟨_,he⟩ | ⟨_,_,he⟩
  · exact (put_ne _ _ he).elim
  · exact (put_eq_up he).1

private lemma SameTrim.unary (h : SameTrim (up a) b) (hn : mass (up a) = mass b)
    (hl : tips (up a) = tips b) : ∃ c, b = up c := by
  rcases decomp b with rfl | ⟨c,d,rfl⟩
  · rw [mass_up,mass_tip] at hn
    have := mass_pos a
    omega
  by_cases hc : c = tip
  · exact ⟨d,by rw [hc]; rfl⟩
  have hd : d = tip := by
    by_contra hd
    obtain ⟨z,hz⟩ := exists_trim hd
    exact hc (trim_up_put ((h _).mpr (.descend c hz)))
  subst d
  obtain ⟨z,hz⟩ := exists_trim hc
  have he := trim_up_put ((h _).mpr (hz.side tip))
  subst z
  have he' := hz.order
  rw [mass_tip] at he'
  rw [mass_up,mass_put,mass_tip] at hn
  rw [mass_two he', mass_two (a := a) (by omega)] at hl
  simp [tips_put] at hl

private lemma same_trim_up (h : SameTrim (up a) (up b)) : SameTrim a b := by
  have aux {x y z : T} (hy : SameTrim (up x) (up y)) (h₀ : Trim x z) : Trim y z := by
    rcases trim_up ((hy (up z)).mp (.descend tip h₀)) with ⟨_,he⟩ | ⟨w,hw,he⟩
    · exact (up_ne _ he).elim
    · rwa [up_inj he]
  exact fun _ => ⟨aux h, aux h.symm⟩

private lemma SameTrim.of_large (h : SameTrim (put a x) b) (ha : a ≠ tip)
    (hm : ∀ y ∈ kids b, mass y ≤ mass x) : put a x = b := by
  obtain ⟨c,hc⟩ := exists_trim ha
  have hd := (h _).mp (hc.side x)
  rcases hd.source (x := x) (by simp) with hx | ⟨y,hy,hy'⟩
  · obtain ⟨d,rfl⟩ := from_child hx
    rw [h.common]
  · exact (hy'.not_ge (hm _ hy)).elim

private lemma rooted_reconstruction (h : SameTrim a b) (hn : mass a = mass b)
    (hl : tips a = tips b) : a = b := by
  induction a using (measure mass).wf.induction generalizing b with
  | h a ih =>
    have unary {x y : T} (hx : SameTrim (up x) y) (hm : mass (up x) = mass y)
        (ht : tips (up x) = tips y) (hk : mass a = mass (up x)) : up x = y := by
      obtain ⟨z,rfl⟩ := hx.unary hm ht
      rw [mass_up,mass_up] at hm
      rw [tips_up,tips_up] at ht
      rw [mass_up] at hk
      exact congrArg up (ih x (show mass x < mass a by omega) (same_trim_up hx) (by omega) ht)
    rcases decomp a with rfl | ⟨u,v,rfl⟩
    · exact (mass_one (hn.symm.trans mass_tip)).symm
    let s := (kids (put u v) + kids b).toFinset
    have hs : s.Nonempty := ⟨v,by simp [s]⟩
    obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image s mass hs
    simp only [s, mem_toFinset,mem_add] at hx
    rcases hx with hx|hx
    · obtain ⟨c,he⟩ := from_child hx
      rw [he] at h hn hl ⊢
      by_cases hc : c = tip
      · subst c
        exact unary h hn hl (congrArg mass he)
      exact h.of_large hc (fun y hy => hmax y (by simp [s,hy]))
    · obtain ⟨c,rfl⟩ := from_child hx
      by_cases hc : c = tip
      · subst c
        exact (unary h.symm hn.symm hl.symm hn).symm
      exact (h.symm.of_large hc (fun y hy => hmax y (mem_toFinset.mpr (mem_add.mpr (.inl hy))))).symm

end

/-! ## Realizations on finite vertex sets -/

section
open Multiset

open Finset

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S A B C : Finset V} {x y z : V} {a b c d : T}

/-- A single edge joins the two disjoint vertex sets. -/
private structure Link (G : SimpleGraph V) (A B : Finset V) (x y : V) : Prop where
  sep : Disjoint A B
  cross : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j ↔ i = x ∧ j = y

private lemma Link.flip (p : Link G A B x y) : Link G B A y x where
  sep := p.sep.symm
  cross i hi j hj := by rw [G.adj_comm,p.cross j hj i hi,and_comm]

private lemma Link.small (p : Link G A B x y) {A' B' : Finset V} (h : A' ⊆ A) (k : B' ⊆ B) :
    Link G A' B' x y :=
  ⟨p.sep.mono h k, fun i hi j hj => p.cross i (h hi) j (k hj)⟩

private lemma Link.turn (p : Link G A B x y) (q : Link G (A ∪ B) C x z) (hx : x ∈ A) :
    Link G (A ∪ C) B x y where
  sep := Finset.disjoint_union_left.mpr ⟨p.sep,(Finset.disjoint_union_left.mp q.sep).2.symm⟩
  cross i hi j hj := by
    rcases Finset.mem_union.mp hi with hi|hi
    · exact p.cross _ hi _ hj
    have hi' : i ≠ x := fun h => Finset.disjoint_left.mp q.sep
      (Finset.mem_union_left B hx) (h ▸ hi)
    have hj' : j ≠ x := fun h => Finset.disjoint_left.mp p.sep hx (h ▸ hj)
    rw [G.adj_comm,q.cross j (Finset.mem_union_right A hj) i hi]
    simp [hi',hj']

private inductive Fits (G : SimpleGraph V) : Finset V → V → T → Prop where
  | one (x : V) : Fits G {x} x tip
  | join {A B : Finset V} {x y : V} {a b : T}
      (p : Fits G A x a) (q : Fits G B y b) (h : Link G A B x y) :
      Fits G (A ∪ B) x (put a b)

private lemma Fits.mem (p : Fits G S x a) : x ∈ S := by
  induction p with
  | one => simp
  | join _ _ _ ih _ => exact Finset.mem_union_left _ ih

private lemma Fits.card (p : Fits G S x a) : S.card = mass a := by
  induction p with
  | one => simp
  | join _ _ h ih ik => rw [Finset.card_union_of_disjoint h.sep,ih,ik,mass_put]

private lemma Fits.single (p : Fits G S x tip) : S = {x} := by
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr p.mem)
    (by simp [p.card])).symm

private lemma Fits.propagate (p : Fits G S x a) {P : V → Prop}
    (step : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → P i → P j)
    {u : V} (hu : u ∈ S) (h : P u) : ∀ v ∈ S, P v := by
  induction p generalizing u with
  | one =>
    intro v hv
    simp only [Finset.mem_singleton] at hu hv
    exact (hu.trans hv.symm) ▸ h
  | @join A B x y a b p q k ih ik =>
    have f : ∀ {w}, w ∈ A → P w → ∀ v ∈ A, P v := @ih (fun i hi j hj => step i (Finset.mem_union_left B hi) j
      (Finset.mem_union_left B hj))
    have g : ∀ {w}, w ∈ B → P w → ∀ v ∈ B, P v := @ik (fun i hi j hj => step i (Finset.mem_union_right A hi) j
      (Finset.mem_union_right A hj))
    have hxy := (k.cross _ p.mem _ q.mem).mpr ⟨rfl,rfl⟩
    have hx := Finset.mem_union_left B p.mem
    have hy := Finset.mem_union_right A q.mem
    rcases Finset.mem_union.mp hu with hu|hu
    · have hA := f hu h
      have hB := g q.mem (step _ hx _ hy hxy (hA _ p.mem))
      exact fun v hv => (Finset.mem_union.mp hv).elim (hA v) (hB v)
    · have hB := g hu h
      have hA := f p.mem (step _ hy _ hx hxy.symm (hB _ q.mem))
      exact fun v hv => (Finset.mem_union.mp hv).elim (hA v) (hB v)

private lemma Fits.inside (p : Fits G S x a) (q : Link G A B x y)
    (hs : S ⊆ A ∪ B) (hx : x ∈ A) (hy : y ∉ S) : S ⊆ A := by
  have aux := p.propagate (P := (· ∈ A)) (by
    intro i _ j hj hij hi
    rcases Finset.mem_union.mp (hs hj) with h'|h'
    · exact h'
    · exact (hy (((q.cross i hi j h').mp hij).2 ▸ hj)).elim) p.mem hx
  exact fun _ h => aux _ h

private lemma Fits.same_split (p : Fits G A x a) (q : Fits G B y b) (k : Link G A B x y)
    {A' B' : Finset V} (p' : Fits G A' x c) (q' : Fits G B' y d) (k' : Link G A' B' x y)
    (he : A ∪ B = A' ∪ B') : A = A' ∧ B = B' := by
  have he' : B ∪ A = B' ∪ A' := by rw [Finset.union_comm B,he,Finset.union_comm]
  exact ⟨Finset.Subset.antisymm
    (p.inside k' (he ▸ Finset.subset_union_left) p'.mem
      (fun hy => Finset.disjoint_left.mp k.sep hy q.mem))
    (p'.inside k (he.symm ▸ Finset.subset_union_left) p.mem
      (fun hy => Finset.disjoint_left.mp k'.sep hy q'.mem)),
    Finset.Subset.antisymm
    (q.inside k'.flip (he' ▸ Finset.subset_union_left) q'.mem
      (fun hx => Finset.disjoint_left.mp k.sep p.mem hx))
    (q'.inside k.flip (he'.symm ▸ Finset.subset_union_left) q.mem
      (fun hx => Finset.disjoint_left.mp k'.sep p'.mem hx))⟩

private def Split (G : SimpleGraph V) (S : Finset V) (x : V) (a : T) (y : V) (b : T) : Prop :=
  ∃ A B c, S = A ∪ B ∧ a = put c b ∧ Fits G A x c ∧ Fits G B y b ∧ Link G A B x y

private lemma Split.more (s : Split G S x a y b) (r : Fits G C z c) (k : Link G S C x z) :
    Split G (S ∪ C) x (put a c) y b := by
  obtain ⟨A,B,d,rfl,rfl,p,q,h⟩ := s
  refine ⟨A ∪ C,B,put d c,?_,put_swap _ _ _, p.join r
    (k.small Finset.subset_union_left (Finset.Subset.refl _)), q, h.turn k p.mem⟩
  rw [Finset.union_assoc,Finset.union_comm B,← Finset.union_assoc]

private lemma Fits.adj (p : Fits G S x a) (hy : y ∈ S) (hxy : G.Adj x y) :
    ∃ b, Split G S x a y b := by
  induction p with
  | one x =>
    rw [Finset.mem_singleton.mp hy] at hxy
    exact (hxy.ne rfl).elim
  | @join A B x z a b p q k ih _ =>
    rcases Finset.mem_union.mp hy with hy|hy
    · obtain ⟨d,hd⟩ := ih hy hxy
      exact ⟨d,hd.more q k⟩
    · have he := ((k.cross _ p.mem _ hy).mp hxy).2
      subst y
      exact ⟨b,A,B,a,rfl,rfl,p,q,k⟩

private lemma Fits.child (p : Fits G S x a) (h : b ∈ kids a) :
    ∃ y, Split G S x a y b := by
  induction p with
  | one => simp at h
  | @join A B x z a d p q k ih _ =>
    rw [kids_put,Multiset.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨z,A,B,a,rfl,rfl,p,q,k⟩
    · obtain ⟨y,hy⟩ := ih h
      exact ⟨y,hy.more q k⟩

private lemma Fits.unique (p : Fits G S x a) (q : Fits G S x b) : a = b := by
  induction p generalizing b with
  | one x =>
    have h := q.card
    exact (mass_one (by simpa using h.symm)).symm
  | @join A B x y u v p₁ p₂ k ih₁ ih₂ =>
    obtain ⟨d,A',B',c,he,rfl,q₁,q₂,k'⟩ := q.adj (Finset.mem_union_right _ p₂.mem)
      ((k.cross _ p₁.mem _ p₂.mem).mpr ⟨rfl,rfl⟩)
    obtain ⟨rfl,rfl⟩ := p₁.same_split p₂ k q₁ q₂ k' he
    rw [ih₁ q₁,ih₂ q₂]

private lemma Fits.rotate (p : Fits G S x a) (hy : y ∈ S) (hxy : G.Adj x y) :
    ∃ b, Fits G S y b := by
  obtain ⟨b,A,B,c,rfl,rfl,p',q,k⟩ := p.adj hy hxy
  rw [Finset.union_comm]
  exact ⟨_,q.join p' k.flip⟩

private lemma Fits.reroot (p : Fits G S x a) (hy : y ∈ S) : ∃ b, Fits G S y b := by
  exact p.propagate (P := fun u => ∃ b, Fits G S u b)
    (fun _ _ _ hj h ⟨_,q⟩ => q.rotate hj h) p.mem ⟨_,p⟩ y hy

end

section
open Multiset

open Finset

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S A B : Finset V} {S' A' B' : Finset W} {x y : V} {a b : T}

private lemma Fits.image (p : Fits G S x a) (H : SimpleGraph W) (f : V → W)
    (hi : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j)
    (ha : ∀ i ∈ S, ∀ j ∈ S, H.Adj (f i) (f j) ↔ G.Adj i j) :
    Fits H (S.image f) (f x) a := by
  induction p with
  | one x => simpa using Fits.one (G := H) (f x)
  | @join A B x y a b p q k ih ik =>
    have iA := fun i (h : i ∈ A) => Finset.mem_union_left B h
    have iB := fun i (h : i ∈ B) => Finset.mem_union_right A h
    rw [Finset.image_union]
    refine (ih (fun i h j h' => hi _ (iA i h) _ (iA j h'))
      (fun i h j h' => ha _ (iA i h) _ (iA j h'))).join
      (ik (fun i h j h' => hi _ (iB i h) _ (iB j h'))
      (fun i h j h' => ha _ (iB i h) _ (iB j h'))) ⟨?_,?_⟩
    · rw [Finset.disjoint_left]
      intro w hw hw'
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hw'
      have he' := hi v (iB _ hv) u (iA _ hu) he
      exact Finset.disjoint_left.mp k.sep hu (he' ▸ hv)
    intro u hu v hv
    obtain ⟨i,h₁,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,h₂,rfl⟩ := Finset.mem_image.mp hv
    rw [ha _ (iA _ h₁) _ (iB _ h₂), k.cross _ h₁ _ h₂]
    exact ⟨fun ⟨h,h'⟩ => ⟨congrArg f h, congrArg f h'⟩, fun ⟨h,h'⟩ =>
      ⟨hi _ (iA _ h₁) _ (iA _ p.mem) h, hi _ (iB _ h₂) _ (iB _ q.mem) h'⟩⟩

private structure Maps (G : SimpleGraph V) (S : Finset V) (H : SimpleGraph W) (S' : Finset W)
    (f : V → W) : Prop where
  mem : ∀ i ∈ S, f i ∈ S'
  inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j
  adj : ∀ i ∈ S, ∀ j ∈ S, H.Adj (f i) (f j) ↔ G.Adj i j

private lemma Maps.merge {f g : V → W} (p : Maps G A H A' f) (q : Maps G B H B' g)
    (hx : x ∈ A) (hy : y ∈ B) (k : Link G A B x y) (k' : Link H A' B' (f x) (g y)) :
    ∃ u, Maps G (A ∪ B) H (A' ∪ B') u ∧ u x = f x := by
  let u := fun i => if i ∈ A then f i else g i
  have ha (i) (hi : i ∈ A) : u i = f i := if_pos hi
  have hb (i) (hi : i ∈ B) : u i = g i := if_neg (fun h => Finset.disjoint_left.mp k.sep h hi)
  have hn (i) (hi : i ∈ A) (j) (hj : j ∈ B) : f i ≠ g j := fun he =>
    Finset.disjoint_left.mp k'.sep (p.mem i hi) (he.symm ▸ q.mem j hj)
  have hc (i) (hi : i ∈ A) (j) (hj : j ∈ B) : H.Adj (u i) (u j) ↔ G.Adj i j := by
    rw [ha i hi,hb j hj,k.cross i hi j hj,k'.cross _ (p.mem _ hi) _ (q.mem _ hj)]
    exact ⟨fun h => ⟨p.inj i hi x hx h.1, q.inj j hj y hy h.2⟩,
      fun h => ⟨congrArg f h.1,congrArg g h.2⟩⟩
  refine ⟨u,⟨?_,?_,?_⟩,ha x hx⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · rw [ha _ hi]
      exact Finset.mem_union_left _ (p.mem _ hi)
    · rw [hb _ hi]
      exact Finset.mem_union_right _ (q.mem _ hi)
  · intro i hi j hj
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
    · rw [ha _ hi,ha _ hj]
      exact p.inj i hi j hj
    · rw [ha _ hi,hb _ hj]
      exact fun he => (hn _ hi _ hj he).elim
    · rw [hb _ hi,ha _ hj]
      exact fun he => (hn _ hj _ hi he.symm).elim
    · rw [hb _ hi,hb _ hj]
      exact q.inj i hi j hj
  · intro i hi j hj
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
    · rw [ha _ hi,ha _ hj]
      exact p.adj i hi j hj
    · exact hc i hi j hj
    · rw [H.adj_comm,G.adj_comm]
      exact hc j hj i hi
    · rw [hb _ hi,hb _ hj]
      exact q.adj i hi j hj

private lemma Fits.maps (p : Fits G S x a) {x' : W} (p' : Fits H S' x' a) :
    ∃ f, Maps G S H S' f ∧ f x = x' := by
  induction p generalizing S' x' with
  | one x =>
    rw [p'.single]
    exact ⟨fun _ => x', ⟨by simp, by simp, by simp⟩,rfl⟩
  | @join A B x y a b p q k ih ik =>
    obtain ⟨y',C,D,c,rfl,he,r,s,k'⟩ := p'.child (b := b) (by simp)
    have ha : a = c := kids_inj ((Multiset.cons_inj_right b).mp
      (by simpa only [kids_put] using congrArg kids he))
    subst c
    obtain ⟨f,hf,rfl⟩ := ih r
    obtain ⟨g,hg,rfl⟩ := ik s
    exact hf.merge hg p.mem q.mem k k'

private lemma Fits.iso [Fintype V] {w : V} {K : SimpleGraph V}
    (p : Fits G univ x a) (q : Fits K univ w a) : Nonempty (G ≃g K) := by
  obtain ⟨f,hf,_⟩ := p.maps q
  have h : Function.Injective f := fun i j => hf.inj i (mem_univ _) j (mem_univ _)
  exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp h),
    fun {i j} => hf.adj i (mem_univ _) j (mem_univ _)⟩⟩

end

/-! ## The correspondence between tree codes and graph deletions -/

section

open Finset

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S A B : Finset V} {x y v : V} {a b c : T}

private lemma fits_tree [Fintype V] (h : G.IsTree) (x : V) : ∃ a, Fits G univ x a := by
  classical
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hv : 1 < Fintype.card V
    swap
    · have he : ({x} : Finset V) = univ := Finset.eq_of_subset_of_card_le
        (Finset.subset_univ _) (by rw [card_univ,card_singleton]; omega)
      rw [← he]
      exact ⟨_,.one x⟩
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hv
    obtain ⟨v,hv⟩ := h.exists_vert_degree_one_of_nontrivial
    obtain ⟨y,hy,honly⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    let U : Set V := {v}ᶜ
    have hu : y ∈ U := hy.ne'
    have h' : (G.induce U).IsTree :=
      ⟨h.connected.induce_compl_singleton_of_degree_eq_one hv,h.isAcyclic.induce U⟩
    have hlt : Fintype.card U < n := by
      rw [← hn]
      exact Fintype.card_lt_of_injective_not_surjective (Subtype.val : U → V)
        Subtype.val_injective (by
          intro hs
          obtain ⟨z,hz⟩ := hs v
          exact z.property hz)
    obtain ⟨a,p⟩ := ih _ hlt h' ⟨y,hu⟩ rfl
    have q := p.image G Subtype.val (fun _ _ _ _ he => Subtype.val_injective he)
      (fun _ _ _ _ => Iff.rfl)
    have he : (univ : Finset U).image Subtype.val = univ.erase v := by
      ext i
      simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun ⟨j,hj⟩ => hj ▸ (show j.val ≠ v from j.property),fun h => ⟨⟨i,h⟩,rfl⟩⟩
    rw [he] at q
    have k : Link G (univ.erase v) {v} y v := by
      refine ⟨by simp, ?_⟩
      intro i _ j hj
      rw [mem_singleton] at hj
      subst j
      exact ⟨fun hi => ⟨honly _ hi.symm,rfl⟩,fun ⟨e,_⟩ => e.symm ▸ hy.symm⟩
    have p' := q.join (.one v) k
    rw [Finset.erase_union_eq v _ (mem_univ v)] at p'
    exact p'.reroot (mem_univ _)

private def nbr (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

private def ends (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter fun v => v ≠ x ∧ (nbr G S v).card = 1

private lemma ends_iff : v ∈ ends G S x ↔ v ∈ S ∧ v ≠ x ∧ (nbr G S v).card = 1 :=
  mem_filter

private lemma ends_sub : ends G S x ⊆ S := filter_subset _ _

private lemma Link.deg (k : Link G A B x y) (hy : y ∈ B) (hv : v ∈ A) :
    (nbr G (A ∪ B) v).card = (nbr G A v).card + if v = x then 1 else 0 := by
  have he : nbr G (A ∪ B) v = nbr G A v ∪ nbr G B v := Finset.filter_union _ _ _
  have hd : Disjoint (nbr G A v) (nbr G B v) :=
    k.sep.mono (filter_subset _ _) (filter_subset _ _)
  rw [he,Finset.card_union_of_disjoint hd]
  by_cases h : v = x
  · have ht : nbr G B v = {y} := by
      ext j
      rw [nbr,mem_filter,mem_singleton]
      exact ⟨fun ⟨hj,h'⟩ => ((k.cross _ hv _ hj).mp h').2, by
        rintro rfl
        exact ⟨hy,(k.cross _ hv _ hy).mpr ⟨h,rfl⟩⟩⟩
    rw [ht,card_singleton,if_pos h]
  · have ht : nbr G B v = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj,h'⟩ := mem_filter.mp hj
      exact h (((k.cross _ hv _ hj).mp h').1)
    rw [ht,card_empty,if_neg h]

private lemma Fits.degree (p : Fits G S x a) : (nbr G S x).card = (kids a).card := by
  induction p with
  | one => simp [nbr]
  | join p q k ih _ => rw [k.deg q.mem p.mem,if_pos rfl,ih,kids_put,Multiset.card_cons]

private lemma Fits.root_zero (p : Fits G S x a) : (nbr G S x).card = 0 ↔ a = tip := by
  rw [p.degree,Multiset.card_eq_zero]
  exact ⟨fun h => kids_inj (h.trans kids_tip.symm),fun h => h.symm ▸ kids_tip⟩

private lemma ends_one (G : SimpleGraph V) (x : V) : ends G {x} x = ∅ := by
  ext
  simp [ends_iff]
  tauto

private lemma ends_join (p : Fits G A x a) (q : Fits G B y b) (k : Link G A B x y) :
    ends G (A ∪ B) x = ends G A x ∪ (if b = tip then {y} else ends G B y) := by
  ext v
  have ha : x ∉ B := fun h => Finset.disjoint_left.mp k.sep p.mem h
  rw [Finset.mem_union,ends_iff,ends_iff]
  by_cases hv : v ∈ A
  · have hn : v ∉ B := fun h => Finset.disjoint_left.mp k.sep hv h
    have hne : v ≠ y := fun h => hn (h.symm ▸ q.mem)
    rw [k.deg q.mem hv]
    have hv' : v ∈ A ∪ B := mem_union_left _ hv
    by_cases hb : b = tip
    · rw [if_pos hb,mem_singleton]
      by_cases h : v = x <;> simp only [hv',hv,h,hne,if_true,if_false] <;> grind
    · rw [if_neg hb,ends_iff]
      by_cases h : v = x <;> simp only [hv',hv,hn,h,if_true,if_false] <;> grind
  by_cases hw : v ∈ B
  · have hn : v ≠ x := fun h => ha (h ▸ hw)
    have hd : (nbr G (A ∪ B) v).card = (nbr G B v).card + if v = y then 1 else 0 := by
      rw [Finset.union_comm, k.flip.deg p.mem hw]
    rw [hd]
    by_cases hy : v = y
    · subst v
      have hz := q.root_zero
      split_ifs <;> simp_all [ends_iff]
    have hb : b ≠ tip := by
      rintro rfl
      exact hy (mem_singleton.mp (q.single ▸ hw))
    simp [ends_iff, hv, hw, hn, hy, hb]
  have hn : v ≠ y := fun h => hw (h.symm ▸ q.mem)
  split_ifs <;> simp [hv,hw,hn,ends_iff]

private lemma Fits.tips (p : Fits G S x a) :
    (ends G S x).card = if a = tip then 0 else LeafRec.tips a := by
  induction p with
  | one => rw [ends_one]; simp
  | @join A B x y a b p q k ih ik =>
    have hs : (if b = tip then ({y} : Finset V) else ends G B y) ⊆ B := by
      split
      · exact singleton_subset_iff.mpr q.mem
      · exact ends_sub
    rw [ends_join p q k, card_union_of_disjoint (k.sep.mono ends_sub hs),
      if_neg (put_ne _ _), tips_put, ih]
    by_cases hb : b = tip
    · simp [hb]
    · rw [if_neg hb,ik,if_neg hb]

private lemma Fits.trim_left (q : Fits G B y b) (k : Link G A B x y)
    (hv : v ∈ A) (p' : Fits G (A.erase v) x c) : Fits G ((A ∪ B).erase v) x (put c b) := by
  have hn := Finset.disjoint_left.mp k.sep hv
  rw [erase_union_distrib,erase_eq_of_notMem hn]
  exact p'.join q (k.small (erase_subset _ _) (Finset.Subset.refl _))

private lemma Fits.trim_right (p : Fits G A x a) (k : Link G A B x y)
    (hv : v ∈ B) (q' : Fits G (B.erase v) y c) : Fits G ((A ∪ B).erase v) x (put a c) := by
  have hn : v ∉ A := fun h => Finset.disjoint_left.mp k.sep h hv
  rw [erase_union_distrib,erase_eq_of_notMem hn]
  exact p.join q' (k.small (Finset.Subset.refl _) (erase_subset _ _))

private lemma Fits.trim_last (p : Fits G A x a) (q : Fits G B y tip) (k : Link G A B x y) :
    Fits G ((A ∪ B).erase y) x a := by
  have hn : y ∉ A := fun h => Finset.disjoint_left.mp k.sep h q.mem
  rw [q.single,erase_union_distrib,erase_eq_of_notMem hn,erase_singleton,union_empty]
  exact p

private lemma Fits.delete (p : Fits G S x a) (hv : v ∈ ends G S x) :
    ∃ b, Trim a b ∧ Fits G (S.erase v) x b := by
  induction p with
  | one => simp [ends_one] at hv
  | @join A B x y a b p q k ih ik =>
    rw [ends_join p q k, Finset.mem_union] at hv
    rcases hv with hv|hv
    · obtain ⟨d,hd,hf⟩ := ih hv
      exact ⟨_,hd.side b,q.trim_left k (ends_sub hv) hf⟩
    by_cases hb : b = tip
    · subst b
      simp only [if_true,mem_singleton] at hv
      subst v
      exact ⟨_,.last _,p.trim_last q k⟩
    rw [if_neg hb] at hv
    obtain ⟨d,hd,hf⟩ := ik hv
    exact ⟨_,.descend _ hd,p.trim_right k (ends_sub hv) hf⟩

private lemma Fits.trim (p : Fits G S x a) (ht : Trim a c) :
    ∃ v ∈ ends G S x, Fits G (S.erase v) x c := by
  induction p generalizing c with
  | one => exact (ht.ne rfl).elim
  | @join A B x y a b p q k ih ik =>
    rw [ends_join p q k]
    rcases trim_put ht with ⟨rfl,rfl⟩|⟨b',hb,rfl⟩|⟨a',ha,rfl⟩
    · exact ⟨y,by simp,p.trim_last q k⟩
    · obtain ⟨v,hv,hf⟩ := ik hb
      exact ⟨v,Finset.mem_union_right _ (by rw [if_neg hb.ne]; exact hv),
        p.trim_right k (ends_sub hv) hf⟩
    · obtain ⟨v,hv,hf⟩ := ih ha
      exact ⟨v,Finset.mem_union_left _ hv,q.trim_left k (ends_sub hv) hf⟩

end

/-! ## Centroids and the ambiguity of the two middle vertices -/

section

open Finset

variable {V : Type} {G K : SimpleGraph V} {S A B C D : Finset V} {x y z w : V}
  {a b c d : T}

private def Central (a : T) := ∀ b ∈ kids a, 2 * mass b ≤ mass a
private def Strict (a : T) := ∀ b ∈ kids a, 2 * mass b < mass a

private lemma Strict.central (h : Strict a) : Central a := fun _ hb => (h _ hb).le

private lemma central_put (ha : mass a = mass b) : Central (put a b) := by
  intro c hc
  rw [kids_put,Multiset.mem_cons] at hc
  rw [mass_put]
  rcases hc with rfl|hc
  · omega
  · have := child_lt hc
    omega

private lemma central_up {m : ℕ} (ha : mass a = m) (hb : mass b + 1 = m) :
    Strict (put a b) := by
  intro c hc
  rw [kids_put,Multiset.mem_cons] at hc
  rw [mass_put]
  rcases hc with rfl|hc
  · omega
  · have := child_lt hc
    omega

private lemma Fits.centroid (p : Fits G S x a) : ∃ y b, Fits G S y b ∧ Central b := by
  suffices ∀ n : ℕ, ∀ {x a}, Fits G S x a → (∀ b ∈ kids a, mass b < n) →
      ∃ y b, Fits G S y b ∧ Central b from this _ p (fun _ h => child_lt h)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v r q hm
    by_cases hc : Central r
    · exact ⟨_,_,q,hc⟩
    unfold Central at hc
    push Not at hc
    obtain ⟨b,hb,hlt⟩ := hc
    have hn := hm _ hb
    obtain ⟨w,A,B,c,rfl,rfl,q₁,q₂,k⟩ := q.child hb
    rw [mass_put] at hlt
    have hr : Fits G (A ∪ B) w (put b c) := by
      rw [Finset.union_comm]
      exact q₂.join q₁ k.flip
    apply ih _ hn hr
    intro z hz
    rw [kids_put, Multiset.mem_cons] at hz
    rcases hz with rfl|hz
    · omega
    exact child_lt hz

private lemma Fits.direction (p : Fits G S x a) (hy : y ∈ S) (hne : y ≠ x) :
    ∃ A B z c d, S = A ∪ B ∧ a = put c d ∧ Fits G A x c ∧ Fits G B z d ∧
      Link G A B x z ∧ y ∈ B := by
  induction p with
  | one => exact (hne (mem_singleton.mp hy)).elim
  | @join A B x z a b p q k ih _ =>
    rcases Finset.mem_union.mp hy with hA|hB
    · obtain ⟨C,D,w,c,d,rfl,rfl,r,s,l,hd⟩ := ih hA hne
      refine ⟨C ∪ B,D,w,put c b,d,?_,put_swap _ _ _,
        r.join q (k.small Finset.subset_union_left (Finset.Subset.refl _)),s,l.turn k r.mem,hd⟩
      rw [Finset.union_assoc,Finset.union_comm D,← Finset.union_assoc]
    · exact ⟨A,B,z,a,b,rfl,rfl,p,q,k,hB⟩

private lemma Fits.stay (p : Fits G S x a) (k : Link G A B z y)
    (hs : S ⊆ A ∪ B) (hx : x ∈ A) (hy : y ∉ S) : S ⊆ A := by
  have aux := p.propagate (P := (· ∈ A)) (by
    intro i _ j hj hij hi
    rcases Finset.mem_union.mp (hs hj) with h'|h'
    · exact h'
    · exact (hy (((k.cross i hi j h').mp hij).2 ▸ hj)).elim) p.mem hx
  exact fun _ h => aux _ h

/-- The ambiguity between two centroids is exactly reversal of the middle edge. -/
private def Alike (a b : T) := a = b ∨ ∃ c d, a = put c d ∧ b = put d c ∧ mass c = mass d

private lemma Alike.symm (h : Alike a b) : Alike b a := by
  rcases h with rfl|⟨u,v,rfl,rfl,he⟩
  · exact .inl rfl
  exact .inr ⟨_,_,rfl,rfl,he.symm⟩

private lemma Alike.eq (h : Alike a b) (ha : Strict a) : a = b := by
  rcases h with rfl|⟨u,v,rfl,rfl,he⟩
  · rfl
  have hm := ha v (by simp)
  rw [mass_put] at hm
  omega

private lemma Fits.alike (p : Fits G S x a) (q : Fits G S y b) (ha : Central a) (hb : Central b) :
    Alike a b := by
  by_cases hxy : x = y
  · subst y
    exact .inl (p.unique q)
  obtain ⟨A,B,z,u,v,rfl,rfl,r,s,k,hy⟩ := p.direction q.mem (Ne.symm hxy)
  obtain ⟨D,C,w,u',v',he,rfl,r',s',k',hx⟩ := q.direction p.mem hxy
  have hs : A ⊆ C := r.stay k'.flip (by rw [Finset.union_comm C,← he]; exact subset_union_left)
    hx (fun h => Finset.disjoint_left.mp k.sep h hy)
  have h₁ := ha v (by simp)
  have h₂ := hb v' (by simp)
  have h₃ := p.card.symm.trans q.card
  have h₄ := Finset.card_le_card hs
  rw [r.card,s'.card] at h₄
  simp only [mass_put] at h₁ h₂ h₃
  have ha' : A = C := Finset.eq_of_subset_of_card_le hs (by rw [r.card,s'.card]; omega)
  have hz := (k.cross _ (ha'.symm ▸ s'.mem) _ hy).mp
    ((k'.flip.cross w s'.mem y r'.mem).mpr ⟨rfl,rfl⟩)
  obtain ⟨rfl,rfl⟩ := hz
  refine .inr ⟨u,v,rfl,?_,by omega⟩
  rw [Finset.union_comm] at q
  exact q.unique (s.join r k.flip)

private lemma Fits.reversed (p : Fits G S x (put a b)) : ∃ y, Fits G S y (put b a) := by
  obtain ⟨y,A,B,c,rfl,h,r,s,k⟩ := p.child (b := b) (by simp)
  have he : a = c := kids_inj ((Multiset.cons_inj_right b).mp
      (by simpa only [kids_put] using congrArg kids h))
  subst c
  exact ⟨y, by rw [Finset.union_comm]; exact s.join r k.flip⟩

end

/-! ## Matching cards and comparing rooted branch orders -/

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S A B C D : Finset V}
  {x y z : V} {a b c d : T}

private def Agree (G H : SimpleGraph V) (S : Finset V) (x : V) :=
  ∀ i ∈ S, i ≠ x → ∀ j ∈ S, j ≠ x → (G.Adj i j ↔ H.Adj i j)

private lemma Agree.symm (h : Agree G H S x) : Agree H G S x :=
  fun i hi he j hj he' => (h i hi he j hj he').symm

private lemma Agree.part (h : Agree G H S x) (hA : A ⊆ S) : Agree G H A x :=
  fun i hi he j hj he' => h i (hA hi) he j (hA hj) he'

private lemma Agree.no_cross (h : Agree G H (A ∪ B) x) (k : Link G A B x y)
    (hx : x ∈ A) (i) (hi : i ∈ A) (hne : i ≠ x) (j) (hj : j ∈ B) :
    ¬ H.Adj i j := by
  have hjx : j ≠ x := fun he => Finset.disjoint_left.mp k.sep hx (he ▸ hj)
  rw [← h _ (mem_union_left _ hi) hne _ (mem_union_right _ hj) hjx,
    k.cross _ hi _ hj]
  exact fun ha => hne ha.1

private lemma Fits.meet (p : Fits G A x a) (q : Fits G B y b) (k : Link G A B x y)
    (r : Fits H (A ∪ B) x c) (h : Agree G H (A ∪ B) x) : ∃ z ∈ B, H.Adj x z := by
  by_contra! hn
  have hA := r.propagate (P := fun i => i ∈ A) (by
    intro i _ j hj hij hi
    rcases mem_union.mp hj with hj|hj
    · exact hj
    by_cases he : i = x
    · subst i
      exact (hn j hj hij).elim
    exact (h.no_cross k p.mem _ hi he _ hj hij).elim) r.mem p.mem y (mem_union_right _ q.mem)
  exact Finset.disjoint_left.mp k.sep hA q.mem

private lemma Fits.side_stay (p : Fits G A x a) (k : Link G A B x y) (r : Fits H D z d)
    (h : Agree G H (A ∪ B) x) (hs : D ⊆ A ∪ B) (hz : z ∈ B) (hd : x ∉ D) :
    D ⊆ B := by
  have aux := r.propagate (P := fun i => i ∈ B) (by
    intro i _ j hj hij hi
    rcases mem_union.mp (hs hj) with hj'|hj'
    · exact (h.no_cross k p.mem _ hj' (fun he => hd (he ▸ hj)) _ hi hij.symm).elim
    exact hj') r.mem hz
  exact fun _ hi => aux _ hi

private def orders (a : T) := (kids a).map mass

@[simp] private lemma orders_put (a b : T) : orders (put a b) = mass b ::ₘ orders a := by
  simp [orders]

private lemma Fits.orders_eq (p : Fits G S x a) (q : Fits H S x b) (h : Agree G H S x) :
    orders a = orders b := by
  induction p generalizing b with
  | one x =>
    have ht := mass_one (a := b) (by simpa using q.card.symm)
    rw [ht]
  | @join A B x y u v p r k ih _ =>
    obtain ⟨z,hz,hxz⟩ := p.meet r k q h
    obtain ⟨w,C,D,t,he,rfl,s,f,k'⟩ := q.adj (mem_union_right _ hz) hxz
    have hD := p.side_stay k f h (by rw [he]; exact subset_union_right)
      hz (fun hx => Finset.disjoint_left.mp k'.sep s.mem hx)
    obtain ⟨w',r'⟩ := r.reroot hz
    have hB := s.side_stay k' r' (he ▸ h.symm) (by rw [← he]; exact subset_union_right)
      f.mem (fun hx => Finset.disjoint_left.mp k.sep p.mem hx)
    have hd := Finset.Subset.antisymm hD hB
    subst D
    have hA : A = C := by
      ext i
      have hu := Finset.ext_iff.mp he i
      have h₁ : i ∈ A → i ∈ B → False := fun hi => Finset.disjoint_left.mp k.sep hi
      have h₂ : i ∈ C → i ∈ B → False := fun hi => Finset.disjoint_left.mp k'.sep hi
      simp only [mem_union] at hu
      tauto
    subst C
    have hv := r.card.symm.trans f.card
    rw [orders_put,orders_put,hv,ih s (h.part subset_union_left)]

private def MatchDeck [Fintype V] (G H : SimpleGraph V) (σ : V ≃ V) : Prop :=
  (∀ v, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) ∧
    ∀ v, ∃ f : V ≃ V, f v = σ v ∧ Agree G (H.comap f) univ v

private lemma match_deck [Fintype V] (hn : 3 ≤ Fintype.card V) (h : SameDeck G H) :
    ∃ σ, MatchDeck G H σ := by
  obtain ⟨σ,h⟩ := h
  refine ⟨σ,deg_eq hn σ h,?_⟩
  intro v
  obtain ⟨e⟩ := h v
  let F := fun x => if h : x = v then σ v else (e ⟨x,h⟩).val
  let I := fun x => if h : x = σ v then v else (e.symm ⟨x,h⟩).val
  have hl : Function.LeftInverse I F := by
    intro i
    by_cases hi : i = v
    · simp [F,I,hi]
    have hh : (e ⟨i,hi⟩).val ≠ σ v := (e ⟨i,hi⟩).property
    simp [I,F,hi,hh]
  have hr : Function.RightInverse I F := by
    intro i
    by_cases hi : i = σ v
    · simp [F,I,hi]
    have hh : (e.symm ⟨i,hi⟩).val ≠ v := (e.symm ⟨i,hi⟩).property
    simp [I,F,hi,hh]
  refine ⟨⟨F,I,hl,hr⟩, show F v = _ by simp [F],?_⟩
  intro i _ hi j _ hj
  change G.Adj i j ↔ H.Adj (F i) (F j)
  simp only [F,dif_neg hi,dif_neg hj]
  exact (e.map_rel_iff (a := ⟨i,hi⟩) (b := ⟨j,hj⟩)).symm

variable [Fintype V] {σ : V ≃ V}

private lemma MatchDeck.symm (h : MatchDeck G H σ) : MatchDeck H G σ.symm := by
  constructor
  · intro v
    simpa using (h.1 (σ.symm v)).symm
  intro v
  obtain ⟨f,hf,ha⟩ := h.2 (σ.symm v)
  rw [Equiv.apply_symm_apply] at hf
  refine ⟨f.symm, f.symm_apply_eq.mpr hf.symm, ?_⟩
  intro i _ hi j _ hj
  have h₁ : f.symm i ≠ σ.symm v := fun he => hi (by rw [f.symm_apply_eq] at he; exact he.trans hf)
  have h₂ : f.symm j ≠ σ.symm v := fun he => hj (by rw [f.symm_apply_eq] at he; exact he.trans hf)
  have he := ha _ (mem_univ _) h₁ _ (mem_univ _) h₂
  change G.Adj (f.symm i) (f.symm j) ↔ H.Adj (f (f.symm i)) (f (f.symm j)) at he
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  exact he.symm

private lemma MatchDeck.orders (h : MatchDeck G H σ) (p : Fits G univ x a)
    (q : Fits H univ (σ x) b) : LeafRec.orders a = LeafRec.orders b := by
  obtain ⟨f,hf,ha⟩ := h.2 x
  have q' := q.image (H.comap f) f.symm (fun _ _ _ _ he => f.symm.injective he)
    (by intro i _ j _; change H.Adj (f (f.symm i)) (f (f.symm j)) ↔ _; simp)
  rw [← hf,Equiv.symm_apply_apply,Finset.image_univ_of_surjective f.symm.surjective] at q'
  exact p.orders_eq q' ha

private lemma nbr_all (G : SimpleGraph V) (v : V) :
    (nbr G univ v).card = (G.neighborSet v).ncard := by
  have he : (↑(nbr G univ v) : Set V) = G.neighborSet v := by ext; simp [nbr]
  rw [← he,Set.ncard_coe_finset]

private lemma Central.branch (ha : Central a) (hn : 3 ≤ mass a) : (kids a).card ≠ 1 := by
  intro he
  obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp he
  have hm := ha b (by rw [hb]; simp)
  have hh := mass_eq a
  rw [hb] at hh
  simp only [Multiset.map_singleton,Multiset.sum_singleton] at hh
  omega

private lemma Fits.central_ends (p : Fits G univ x a) (ha : Central a) (hn : 3 ≤ mass a) :
    ends G univ x = univ.filter (fun v => (G.neighborSet v).ncard = 1) := by
  ext v
  rw [ends_iff,mem_filter,nbr_all]
  by_cases hv : v = x
  · subst v
    rw [← nbr_all,p.degree]
    simp [ha.branch hn]
  simp [hv]

private lemma Fits.all_tips (p : Fits G univ x a) (ha : Central a) (hn : 3 ≤ mass a) :
    (univ.filter (fun v => (G.neighborSet v).ncard = 1)).card = LeafRec.tips a := by
  have ht : a ≠ tip := by
    intro h
    rw [h,mass_tip] at hn
    omega
  rw [← p.central_ends ha hn,p.tips,if_neg ht]

private lemma MatchDeck.tips (h : MatchDeck G H σ) (p : Fits G univ x a) (q : Fits H univ y b)
    (ha : Central a) (hb : Central b) (hn : 3 ≤ mass a) (hn' : 3 ≤ mass b) :
    LeafRec.tips a = LeafRec.tips b := by
  rw [← p.all_tips ha hn, ← q.all_tips hb hn']
  exact Finset.card_equiv σ (by intro v; simp only [mem_filter,mem_univ,h.1 v])

private lemma MatchDeck.transfer (h : MatchDeck G H σ) (v : V)
    (p : Fits G (univ.erase v) x a) :
    ∃ y, Fits H (univ.erase (σ v)) y a := by
  obtain ⟨f,hf,ha⟩ := h.2 v
  have r := p.image H f (fun _ _ _ _ he => f.injective he)
    (fun i hi j hj => (ha _ (mem_univ _) (mem_erase.mp hi).1 _ (mem_univ _)
      (mem_erase.mp hj).1).symm)
  have he : (univ.erase v).image f = univ.erase (σ v) := by
    ext i
    rw [mem_image,mem_erase,← hf]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨fun he => (mem_erase.mp hj).1 (f.injective he),mem_univ _⟩
    · rintro ⟨hi,_⟩
      exact ⟨f.symm i,mem_erase.mpr ⟨fun he => hi (f.symm_apply_eq.mp he),mem_univ _⟩,
        f.apply_symm_apply i⟩
  rw [he] at r
  exact ⟨_,r⟩

end

/-! ## Comparing central rootings after a leaf deletion -/

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S : Finset V}
  {x y : V} {a b c d u v : T}

/-- Change of root along one edge. -/
private def Turn (a b : T) := a = b ∨ ∃ c d, a = put c d ∧ b = put d c

private lemma Turn.refl (a : T) : Turn a a := .inl rfl
private lemma Turn.rev (a b : T) : Turn (put a b) (put b a) := .inr ⟨a,b,rfl,rfl⟩

private lemma Fits.turn (p : Fits G S x a) (h : Turn a b) : ∃ y, Fits G S y b := by
  rcases h with rfl|⟨u,v,rfl,rfl⟩
  · exact ⟨_,p⟩
  exact p.reversed

private def View (a b : T) := ∀ {c d}, Turn a c → Turn b d → Central c → Central d → Alike c d
private def Cover (a b : T) := ∀ c, Trim a c → ∃ d, Trim b d ∧ View c d

private lemma MatchDeck.cover [Fintype V] {σ : V ≃ V} (h : MatchDeck G H σ)
    (p : Fits G univ x a) (q : Fits H univ y b)
    (ha : Central a) (hb : Central b) (hn : 3 ≤ mass a) (hn' : 3 ≤ mass b) :
    Cover a b := by
  intro c hc
  obtain ⟨v,hv,r⟩ := p.trim hc
  have hv' : σ v ∈ ends H univ y := by
    rw [p.central_ends ha hn,mem_filter] at hv
    rw [q.central_ends hb hn',mem_filter]
    exact ⟨mem_univ _,(h.1 v).symm.trans hv.2⟩
  obtain ⟨d,hd,s⟩ := q.delete hv'
  obtain ⟨z,t⟩ := h.transfer _ r
  refine ⟨d,hd,?_⟩
  intro c' d' h₁ h₂ hc' hd'
  obtain ⟨_,p'⟩ := t.turn h₁
  obtain ⟨_,q'⟩ := s.turn h₂
  exact p'.alike q' hc' hd'

private def Small (a : T) := ∀ b ∈ kids a, 2 * mass b + 1 < mass a

private lemma Small.strict (h : Small a) : Strict a := by
  intro b hb
  have := h b hb
  omega

private lemma Trim.bound (h : Trim a b) (hc : c ∈ kids b) : ∃ d ∈ kids a, mass c ≤ mass d := by
  rcases h.source hc with hc|⟨d,hd,he⟩
  · exact ⟨_,hc,le_rfl⟩
  exact ⟨_,hd,he.le⟩

private lemma Trim.central (h : Trim a b) (ha : Strict a) : Central b := by
  intro c hc
  obtain ⟨d,hd,he⟩ := h.bound hc
  have := ha d hd
  rw [h.order] at this
  omega

private lemma Trim.strict (h : Trim a b) (ha : Small a) : Strict b := by
  intro c hc
  obtain ⟨d,hd,he⟩ := h.bound hc
  have := ha d hd
  rw [h.order] at this
  omega

private lemma Cover.small (h : Cover a b) (ha : Small a) (hb : Small b) (hc : Trim a c) :
    Trim b c := by
  obtain ⟨d,hd,hv⟩ := h c hc
  have he := hv (.refl _) (.refl _) (hc.strict ha).central (hd.strict hb).central
  rwa [he.eq (hc.strict ha)]

private lemma Cover.reconstruct (h : Cover a b) (k : Cover b a) (ha : Small a) (hb : Small b)
    (hn : mass a = mass b) (ht : tips a = tips b) : a = b :=
  rooted_reconstruction (fun _ => ⟨h.small ha hb, k.small hb ha⟩) hn ht

private def Pair (a b c d : T) := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private lemma Pair.flip (h : Pair a b c d) : Pair b a c d := by unfold Pair at *; tauto
private lemma Pair.swap (h : Pair a b c d) : Pair a b d c := by unfold Pair at *; tauto
private lemma Pair.rev (h : Pair a b c d) : Pair c d a b := by unfold Pair at *; grind
private lemma Pair.trans (h : Pair a b c d) (k : Pair c d u v) : Pair a b u v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact k
  · exact k.flip
private lemma Pair.self (a b : T) : Pair a b a b := .inl ⟨rfl,rfl⟩

private lemma Pair.up_iff : Pair (up a) (up b) (up c) (up d) ↔ Pair a b c d := by
  simp only [Pair,up_inj.eq_iff]

/-- In a balanced tree record both halves. On the shortened half put
a temporary root, so both entries have their original order. -/
private def Draw (a b x y : T) := ∃ c d e, Pair a b c d ∧ Trim c e ∧ Pair x y (up e) d

private lemma Draw.left {x y : T} (h : Draw a b x y) : Draw b a x y := by
  obtain ⟨c,d,e,hc,ht,he⟩ := h
  exact ⟨c,d,e,hc.flip,ht,he⟩

private lemma Draw.right {x y : T} (h : Draw a b x y) : Draw a b y x := by
  obtain ⟨c,d,e,hc,ht,he⟩ := h
  exact ⟨c,d,e,hc,ht,he.flip⟩

private lemma Draw.mk (b : T) (ht : Trim a c) : Draw a b (up c) b :=
  ⟨a,b,c,Pair.self _ _,ht,Pair.self _ _⟩

private lemma Draw.up_iff (ha : a ≠ tip) (hb : b ≠ tip) :
    Draw (up a) (up b) (up u) (up v) ↔ Draw a b u v := by
  constructor
  · rintro ⟨c,d,e,hp,ht,he⟩
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨e',he',rfl⟩ := (trim_up ht).resolve_left (fun h => ha h.1)
      exact ⟨_,_,_,Pair.self _ _,he',Pair.up_iff.mp he⟩
    · obtain ⟨e',he',rfl⟩ := (trim_up ht).resolve_left (fun h => hb h.1)
      exact ⟨_,_,_,(Pair.self _ _).swap,he',Pair.up_iff.mp he⟩
  rintro ⟨c,d,e,hp,ht,he⟩
  exact ⟨_,_,_,Pair.up_iff.mpr hp,.descend tip ht,Pair.up_iff.mpr he⟩

private def Unary (a : T) := ∃ c, a = up c

private lemma unary (a : T) : Unary (up a) := ⟨_,rfl⟩

private lemma Draw.see (h : Draw a b u v) (hv : ¬ Unary v) :
    (v = a ∧ ∃ t, Trim b t ∧ u = up t) ∨ (v = b ∧ ∃ t, Trim a t ∧ u = up t) := by
  obtain ⟨c,d,e,hp,ht,hq⟩ := h
  rcases hq with ⟨rfl,rfl⟩|⟨_,he⟩
  · rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨rfl,_,ht,rfl⟩
    · exact .inl ⟨rfl,_,ht,rfl⟩
  exact (hv ⟨_,he⟩).elim

private lemma Draw.fixed (h : Draw a b (up u) b) (hb : ¬ Unary b) : Trim a u := by
  rcases h.see hb with ⟨rfl,t,ht,he⟩|⟨_,t,ht,he⟩ <;> rwa [up_inj he]

private def Draws (a b c d : T) := ∀ u v, Draw a b u v ↔ Draw c d u v

private lemma Draws.symm (h : Draws a b c d) : Draws c d a b := fun u v => (h u v).symm

private lemma Draws.flip (h : Draws a b c d) : Draws b a c d :=
  fun u v => ⟨fun hd => (h u v).mp hd.left,fun hd => ((h u v).mpr hd).left⟩

private lemma Draws.swap (h : Draws a b c d) : Draws a b d c := h.symm.flip.symm

private lemma Draws.align (h : Draws a b c b) (hb : ¬ Unary b) (hn : mass a = mass c)
    (ht : tips a + tips b = tips c + tips b) : a = c := by
  refine rooted_reconstruction ?_ hn (Nat.add_right_cancel ht)
  intro u
  exact ⟨fun hv => ((h _ _).mp (.mk b hv)).fixed hb,
    fun hv => ((h _ _).mpr (.mk b hv)).fixed hb⟩

private lemma Draws.fixed (h : Draws a b c d) (hb : ¬ Unary b) (ha : a ≠ tip)
    (hm : mass a = mass c) (hm' : mass a = mass d)
    (ht : tips a + tips b = tips c + tips d) : Pair a b c d := by
  obtain ⟨e,he⟩ := exists_trim ha
  rcases ((h _ _).mp (.mk b he)).see hb with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · rw [add_comm (tips b) (tips d)] at ht
    exact .inr ⟨h.swap.align hb hm' ht,rfl⟩
  exact .inl ⟨h.align hb hm ht,rfl⟩

private lemma Draws.reconstruct {m : ℕ} (h : Draws a b c d)
    (ha : mass a = m) (hb : mass b = m) (hc : mass c = m) (hd : mass d = m)
    (ht : tips a + tips b = tips c + tips d) : Pair a b c d := by
  induction m using Nat.strong_induction_on generalizing a b c d with
  | h m ih =>
    have := mass_pos a
    by_cases h₁ : m = 1
    · rw [h₁] at ha hb hc hd
      rw [mass_one ha,mass_one hb,mass_one hc,mass_one hd]
      exact .self _ _
    by_cases h₂ : m = 2
    · rw [h₂] at ha hb hc hd
      rw [mass_two ha,mass_two hb,mass_two hc,mass_two hd]
      exact .self _ _
    have hn (t : T) (he : mass t = m) : t ≠ tip := by
      rintro rfl
      rw [mass_tip] at he
      omega
    by_cases hu : Unary b
    swap
    · exact h.fixed hu (hn a ha) (by omega) (by omega) ht
    by_cases hv : Unary a
    swap
    · exact (h.flip.fixed hv (hn b hb) (by omega) (by omega) (by rwa [add_comm (tips b)])).flip
    by_cases hw : Unary d
    swap
    · exact (h.symm.fixed hw (hn c hc) (by omega) (by omega) ht.symm).rev
    by_cases hz : Unary c
    swap
    · exact (h.symm.flip.fixed hz (hn d hd) (by omega) (by omega)
        (by rw [add_comm (tips d)]; exact ht.symm)).flip.rev
    obtain ⟨u,rfl⟩ := hv
    obtain ⟨v,rfl⟩ := hu
    obtain ⟨w,rfl⟩ := hz
    obtain ⟨z,rfl⟩ := hw
    simp only [mass_up] at ha hb hc hd
    simp only [tips_up] at ht
    have hne (t : T) (he : mass t + 1 = m) : t ≠ tip := by
      rintro rfl
      rw [mass_tip] at he
      omega
    refine Pair.up_iff.mpr (ih (m - 1) (by omega) ?_ (by omega) (by omega) (by omega)
      (by omega) ht)
    intro i j
    rw [← Draw.up_iff (hne u ha) (hne v hb),← Draw.up_iff (hne w hc) (hne z hd)]
    exact h _ _

end

/-! ## Even orders and equal halves -/

section

variable {a b c d u v s t : T} {m : ℕ} {k : Bool}

private lemma put_large (h : put a b = put c d) (hm : mass a ≤ mass d) : a = c ∧ b = d := by
  rcases put_eq h with he|⟨e,rfl,_⟩
  · exact he
  rw [mass_put] at hm
  have := mass_pos e
  omega

private lemma Alike.pair (h : Alike (put a b) (put c d))
    (ha : mass a = m) (hc : mass c = m) (hd : mass d = m) : Pair a b c d := by
  rcases h with he|⟨u,v,he,he',hm⟩
  · exact .inl (put_large he (by omega))
  have hn := congrArg mass he'
  rw [mass_put,mass_put] at hn
  obtain ⟨rfl,rfl⟩ := put_large he (by omega)
  obtain ⟨rfl,rfl⟩ := put_large he' (by omega)
  exact .inr ⟨rfl,rfl⟩

private def middle (k : Bool) (a b : T) := put (if k then up a else a) b
private def face (k : Bool) (a b : T) := put b (if k then up a else a)

private lemma face_central (k : Bool) (ha : mass a + 1 = m) (hb : mass b = m) :
    Central (face k a b) := by
  cases k
  · exact (central_up hb ha).central
  exact central_put (hb.trans (by simpa using ha.symm))

private lemma face_ident (h : Alike (face k a b) (face k c d))
    (ha : mass a + 1 = m) (hb : mass b = m) (hc : mass c + 1 = m) (hd : mass d = m) :
    Pair (up a) b (up c) d := by
  cases k
  · have he : put b a = put d c := h.eq (central_up hb ha)
    rcases put_eq he with ⟨rfl,rfl⟩|⟨e,rfl,rfl⟩
    · exact .self _ _
    rw [mass_put] at hb
    rw [mass_one (a := e) (by omega)]
    exact .inr ⟨rfl,rfl⟩
  · change Alike (put b (up a)) (put d (up c)) at h
    exact (h.pair hb hd (by simpa using hc)).flip.swap

private lemma middle_swap (a b : T) : middle true a b = middle true b a :=
  put_swap tip _ _

private lemma middle_ne (k : Bool) (ha : 2 ≤ mass a) (b : T) :
    tips (middle k a b) = tips a + tips b := by
  have hn : a ≠ tip := by rintro rfl; simp at ha
  cases k <;> simp [middle,tips_put,hn]

private lemma trim_middle {k : Bool} (ha : 2 ≤ mass a) (hb : 2 ≤ mass b) (h : Trim (middle k a b) t) :
    ∃ x y, Draw a b (up x) y ∧ Turn t (face k x y) ∧
      (mass x + 1 = mass a ∧ mass y = mass b ∨ mass x + 1 = mass b ∧ mass y = mass a) := by
  cases k
  · change Trim (put a b) t at h
    rcases trim_put h with ⟨rfl,_⟩|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · simp at hb
    · exact ⟨x,a,(Draw.mk a hx).left,.refl _,.inr ⟨hx.order.symm,rfl⟩⟩
    · exact ⟨x,b,.mk b hx,.rev _ _,.inl ⟨hx.order.symm,rfl⟩⟩
  change Trim (put (up a) b) t at h
  rcases trim_put h with ⟨rfl,_⟩|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · simp at hb
  · rw [show put (up a) x = put (up x) a from middle_swap _ _]
    exact ⟨x,a,(Draw.mk a hx).left,.rev _ _,.inr ⟨hx.order.symm,rfl⟩⟩
  · rcases trim_up hx with ⟨rfl,_⟩|⟨u,hu,rfl⟩
    · simp at ha
    exact ⟨u,b,.mk b hu,.rev _ _,.inl ⟨hu.order.symm,rfl⟩⟩

private lemma draw_middle (k : Bool) (hp : Pair a b u v) (h : Trim u s) :
    ∃ t, Trim (middle k a b) t ∧ Turn t (face k s v) := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases k
    · exact ⟨_,h.side b,.rev _ _⟩
    exact ⟨_,(Trim.descend tip h).side b,.rev _ _⟩
  · cases k
    · exact ⟨_,.descend a h,.refl _⟩
    · rw [middle_swap]
      exact ⟨_,(Trim.descend tip h).side a,.rev _ _⟩

private lemma Cover.draw (h : Cover (middle k a b) (middle k c d))
    (ha : mass a = m) (hb : mass b = m) (hc : mass c = m) (hd : mass d = m)
    (hm : 2 ≤ m) (ht : Draw a b u v) : Draw c d u v := by
  obtain ⟨i,j,e,hp,he,hq⟩ := ht
  obtain ⟨r,hr,hr'⟩ := draw_middle k hp he
  obtain ⟨s,hs,hv⟩ := h _ hr
  obtain ⟨x,y,hxy,hw,heq⟩ := trim_middle (hc.symm ▸ hm) (hd.symm ▸ hm) hs
  obtain ⟨hx,hy⟩ : mass x + 1 = m ∧ mass y = m := by rcases heq with h|h <;> omega
  obtain ⟨he',hj⟩ : mass e + 1 = m ∧ mass j = m := by
    have := he.order
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hi := face_ident (hv hr' hw (face_central k he' hj) (face_central k hx hy))
    he' hj hx hy
  obtain ⟨r',s',z',hp',ht',hq'⟩ := hxy
  exact ⟨_,_,_,hp',ht',hq.trans (hi.trans hq')⟩

private lemma balanced (h : Cover (middle k a b) (middle k c d))
    (h' : Cover (middle k c d) (middle k a b))
    (ha : mass a = m) (hb : mass b = m) (hc : mass c = m) (hd : mass d = m)
    (hm : 2 ≤ m) (ht : tips (middle k a b) = tips (middle k c d)) :
    Alike (middle k a b) (middle k c d) := by
  have hs : Draws a b c d := fun _ _ => ⟨h.draw ha hb hc hd hm,h'.draw hc hd ha hb hm⟩
  rw [middle_ne k (a := a) (by omega) b,middle_ne k (a := c) (by omega) d] at ht
  rcases hs.reconstruct ha hb hc hd ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl rfl
  cases k
  · exact .inr ⟨_,_,rfl,rfl,ha.trans hb.symm⟩
  exact .inl (middle_swap _ _)

end

/-! ## Inverting the centering operation at an odd order -/

section

variable {a b c d u v : T} {m : ℕ}

private def Below (a : T) (m : ℕ) := ∀ t ∈ kids a, mass t < m

private lemma strict_short (ha : mass a = m + 1) (hu : mass u + 1 = m) (h : Below a m) :
    Strict (put a u) := by
  intro v hv
  rw [mass_put]
  rw [kids_put,Multiset.mem_cons] at hv
  rcases hv with rfl|hv
  · omega
  have := h v hv
  omega

private lemma strict_not_pair (h : Alike a (put c d)) (ha : Strict a) (he : mass c = mass d) :
    False := by
  rw [h.eq ha] at ha
  have := ha d (by simp)
  rw [mass_put] at this
  omega

private lemma Cover.odd_large (h : Cover (put a b) (put c d))
    (ha : mass a = m + 1) (hb : mass b = m) (hc : mass c = m + 1) (hd : mass d = m)
    (hm : 2 ≤ m) (hs : Below c m) (ht : Trim a u) :
    ∃ v, Trim c v ∧ Pair u b v d := by
  obtain ⟨z,hz,hv⟩ := h _ (ht.side b)
  have hu : mass u = m := by have := ht.order; omega
  have h₁ : Central (put u b) := central_put (hu.trans hb.symm)
  rcases trim_put hz with ⟨rfl,_⟩|⟨w,hw,rfl⟩|⟨w,hw,rfl⟩
  · rw [mass_tip] at hd
    omega
  · have hw' := strict_short hc (hw.order.symm.trans hd) hs
    exact (strict_not_pair (hv (.refl _) (.refl _) h₁ hw'.central).symm hw'
      (hu.trans hb.symm)).elim
  · have hw' : mass w = m := by have := hw.order; omega
    exact ⟨w,hw,(hv (.refl _) (.refl _) h₁ (central_put (hw'.trans hd.symm))).pair hu hw' hd⟩

private lemma Cover.odd_small (h : Cover (put a b) (put c d))
    (ha : mass a = m + 1) (hb : mass b = m) (hc : mass c = m + 1) (hd : mass d = m)
    (hm : 2 ≤ m) (hs : Below a m) (hs' : Below c m) (ht : Trim b u) :
    ∃ v, Trim d v ∧ put a u = put c v := by
  obtain ⟨z,hz,hv⟩ := h _ (.descend a ht)
  have h₁ := strict_short ha (ht.order.symm.trans hb) hs
  rcases trim_put hz with ⟨rfl,_⟩|⟨w,hw,rfl⟩|⟨w,hw,rfl⟩
  · rw [mass_tip] at hd
    omega
  · have hw' := strict_short hc (hw.order.symm.trans hd) hs'
    exact ⟨w,hw,(hv (.refl _) (.refl _) h₁.central hw'.central).eq h₁⟩
  · have hw' : mass w = mass d := by have := hw.order; omega
    exact (strict_not_pair (hv (.refl _) (.refl _) h₁.central (central_put hw')) h₁ hw').elim

private lemma odd_solve (h : Cover (put a b) (put c d)) (k : Cover (put c d) (put a b))
    (ha : mass a = m + 1) (hb : mass b = m) (hc : mass c = m + 1) (hd : mass d = m)
    (hm : 2 ≤ m) (hs : Below a m) (hs' : Below c m)
    (ht : tips (put a b) = tips (put c d)) : put a b = put c d := by
  have hna : a ≠ tip := by rintro rfl; rw [mass_tip] at ha; omega
  have hnb : b ≠ tip := by rintro rfl; rw [mass_tip] at hb; omega
  have hnc : c ≠ tip := by rintro rfl; rw [mass_tip] at hc; omega
  have hmain : ∀ u, Trim a u → ∃ v, Trim c v ∧ Pair u b v d :=
    fun _ => h.odd_large ha hb hc hd hm hs'
  have he : b = d := by
    by_contra hne
    have hconst : ∀ u, Trim a u → u = d := by
      intro u hu
      obtain ⟨v,_,hp⟩ := hmain _ hu
      exact (hp.resolve_left (fun e => hne e.2)).1
    obtain ⟨u,hu⟩ := exists_trim hnb
    obtain ⟨v,hv,he⟩ := h.odd_small ha hb hc hd hm hs hs' hu
    rcases put_eq he with ⟨rfl,_⟩|⟨e,rfl,rfl⟩
    · obtain ⟨t,ht'⟩ := exists_trim hna
      obtain ⟨s,hs'',hp⟩ := hmain t ht'
      have hr := hconst _ hs''
      exact hne ((hp.resolve_left (fun h' => hne h'.2)).2.trans hr)
    have hu' := hu.order
    have hv' := hv.order
    rw [mass_put] at ha
    have he' : e = up tip := mass_two (by omega)
    subst e
    have hd' := hconst _ ((Trim.last tip).side v)
    by_cases hn : v = tip
    · have he'' := mass_one (a := u) (by rw [hn,mass_tip] at hv'; omega)
      rw [hn,he''] at hmain
      obtain ⟨s,hs'',hp⟩ := hmain _ ((Trim.last tip).side tip)
      have hs₁ : s = d := by rw [hn] at hconst; exact hconst s hs''
      exact hne ((hp.resolve_left (fun h' => hne h'.2)).2.trans hs₁)
    obtain ⟨s,hs''⟩ := exists_trim hn
    have heq := (hconst _ (.descend (up tip) hs'')).trans hd'.symm
    exact up_ne tip (put_eq_up (c := v) heq).1
  subst d
  have heq : SameTrim a c := by
    intro u
    constructor
    · intro hu
      obtain ⟨v,hv,hp⟩ := hmain u hu
      rcases hp with ⟨rfl,_⟩|⟨rfl,rfl⟩ <;> exact hv
    intro hu
    obtain ⟨v,hv,hp⟩ := k.odd_large hc hd ha hb hm hs hu
    rcases hp with ⟨rfl,_⟩|⟨rfl,rfl⟩ <;> exact hv
  rw [tips_put,tips_put,if_neg hna,if_neg hnc] at ht
  rw [rooted_reconstruction heq (by omega) (Nat.add_right_cancel ht)]

end

/-! ## Reconstruction of trees -/

section

open Finset
variable {V : Type} {G H : SimpleGraph V} {a b c d : T}

private lemma child_match (h : orders a = orders b) (hc : c ∈ kids a) :
    ∃ d ∈ kids b, mass d = mass c := by
  have hm : mass c ∈ orders a := Multiset.mem_map.mpr ⟨c,hc,rfl⟩
  rw [h] at hm
  exact Multiset.mem_map.mp hm

private lemma central_of_orders (h : orders a = orders b) (hn : mass a = mass b)
    (ha : Central a) : Central b := by
  intro d hd
  obtain ⟨c,hc,he⟩ := child_match h.symm hd
  rw [← hn,← he]
  exact ha c hc

private lemma small_of_orders (h : orders a = orders b) (hn : mass a = mass b)
    (ha : Small a) : Small b := by
  intro d hd
  obtain ⟨c,hc,he⟩ := child_match h.symm hd
  rw [← hn,← he]
  exact ha c hc

private lemma odd_mid (h : Cover (put a b) (put c d)) (h' : Cover (put c d) (put a b))
    (ho : orders a = orders c) (ha : mass a = mass b + 1) (hc : mass c = mass b + 1)
    (hd : mass d = mass b) (hm : 2 ≤ mass b)
    (ht : tips (put a b) = tips (put c d)) : Alike (put a b) (put c d) := by
  by_cases hs : Below a (mass b)
  · have hs' : Below c (mass b) := by
      intro t hmem
      obtain ⟨u,hu,he⟩ := child_match ho.symm hmem
      rw [← he]
      exact hs _ hu
    exact .inl (odd_solve h h' ha rfl hc hd hm hs hs' ht)
  unfold Below at hs
  push Not at hs
  obtain ⟨u,hu,he⟩ := hs
  have hl := child_lt hu
  obtain ⟨v,hv,hv'⟩ := child_match ho hu
  obtain ⟨e,rfl⟩ := from_child hu
  obtain ⟨f,rfl⟩ := from_child hv
  rw [mass_put] at ha hc hl
  have h₁ : e = tip := mass_one (by omega)
  have h₂ : f = tip := mass_one (by omega)
  subst e f
  exact balanced (k := true) (a := u) (b := b) (c := v) (d := d)
    h h' (by omega) rfl (by omega) hd hm ht

private lemma recover_center (h : Cover a b) (k : Cover b a) (ha : Central a)
    (hn : 5 ≤ mass a) (he : mass a = mass b) (ho : orders a = orders b)
    (ht : tips a = tips b) : Alike a b := by
  by_cases hs : Small a
  · exact .inl (h.reconstruct k hs (small_of_orders ho he hs) he ht)
  unfold Small at hs
  push Not at hs
  obtain ⟨u,hu,hl⟩ := hs
  have hh := ha u hu
  obtain ⟨v,hv,hv'⟩ := child_match ho hu
  obtain ⟨e,rfl⟩ := from_child hu
  obtain ⟨f,rfl⟩ := from_child hv
  rw [mass_put] at hn he hh hl
  rw [mass_put] at he
  have hm : 2 ≤ mass u := by omega
  by_cases ht' : mass e = mass u
  · exact balanced (k := false) (a := e) (b := u) (c := f) (d := v)
      h k ht' rfl (by omega) hv' hm ht
  rw [orders_put,orders_put,hv',Multiset.cons_inj_right] at ho
  exact odd_mid h k ho (by omega) (by omega) hv' hm ht

private lemma Fits.of_alike {S : Finset V} {x : V} (p : Fits G S x a) (h : Alike a b) :
    ∃ y, Fits G S y b := by
  rcases h with rfl|⟨u,v,rfl,rfl,_⟩
  · exact ⟨x,p⟩
  exact p.reversed

/-- Reconstruction of trees. The only global data used besides the leaf cards
are degrees and the component orders in a card at a centroid. -/
theorem tree_reconstruction [Fintype V] (hn : 5 ≤ Fintype.card V)
    (ht : G.IsTree) (hh : H.Connected) (hd : SameDeck G H) : Nonempty (G ≃g H) := by
  have hn₃ : 3 ≤ Fintype.card V := by omega
  have ht' : H.IsTree := by
    obtain ⟨σ,hσ⟩ := hd
    have he := edges_eq hn₃ σ hσ
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hh,?_⟩
    change H.edgeSet.ncard + 1 = _
    rw [← he]
    exact (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  obtain ⟨σ,h⟩ := match_deck hn₃ hd
  obtain ⟨v⟩ := ht.connected.nonempty
  obtain ⟨_,p⟩ := fits_tree ht v
  obtain ⟨x,a,r,ha⟩ := p.centroid
  obtain ⟨b,s⟩ := fits_tree ht' (σ x)
  have ho := h.orders r s
  have he := r.card.symm.trans s.card
  have hb := central_of_orders ho he ha
  rw [← card_univ] at hn
  have hn' : 5 ≤ mass a := by rwa [← r.card]
  have h₁ : 3 ≤ mass a := by omega
  have h₂ : 3 ≤ mass b := by omega
  have h₃ := h.tips r s ha hb h₁ h₂
  have hv := recover_center (h.cover r s ha hb h₁ h₂)
    (h.symm.cover s r hb ha h₂ h₁) ha hn' he ho h₃
  obtain ⟨_,r'⟩ := r.of_alike hv
  exact r'.iso s

end

/-! ## The core and its rooted attached trees -/

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S A B C D : Finset V}
  {x y z w : V} {a b : T} {p q : V → V} {r s : V → T}

private def cell (S : Finset V) (p : V → V) (x : V) := S.filter fun i => p i = x

private lemma in_cell : y ∈ cell S p x ↔ y ∈ S ∧ p y = x := mem_filter
private lemma cell_sub : cell S p x ⊆ S := filter_subset _ _

private structure Forest (G : SimpleGraph V) (S C : Finset V) (p : V → V) (r : V → T) : Prop where
  sub : C ⊆ S
  proj : ∀ i ∈ S, p i ∈ C
  fix : ∀ x ∈ C, p x = x
  apart : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → p i ≠ p j → i ∈ C ∧ j ∈ C
  fits : ∀ x ∈ C, Fits G (cell S p x) x (r x)

private def Thick (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ x ∈ C, 2 ≤ (nbr G C x).card

private structure Crown (G : SimpleGraph V) (S C : Finset V) (p : V → V) (r : V → T) : Prop
    extends Forest G S C p r where
  thick : Thick G C

private lemma forest_first (G : SimpleGraph V) (S : Finset V) : Forest G S S id (fun _ => tip) := by
  refine ⟨Finset.Subset.refl _,fun _ h => h,fun _ _ => rfl,fun _ hi _ hj _ _ => ⟨hi,hj⟩,?_⟩
  intro x hx
  have he : cell S id x = {x} := by
    ext i
    simp only [in_cell,id_eq,mem_singleton]
    exact ⟨And.right,fun he => ⟨he.symm ▸ hx,he⟩⟩
  rw [he]
  exact Fits.one _

private lemma Forest.link (h : Forest G S C p r) (hxy : G.Adj x y) :
    Link G (cell S p x) (cell S p y) x y := by
  refine ⟨?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hi hj => hxy.ne
      ((in_cell.mp hi).2.symm.trans (in_cell.mp hj).2)
  intro i hi j hj
  obtain ⟨hi,he⟩ := in_cell.mp hi
  obtain ⟨hj,hf⟩ := in_cell.mp hj
  constructor
  · intro hij
    have hne : p i ≠ p j := by rw [he,hf]; exact hxy.ne
    obtain ⟨hu,hv⟩ := h.apart _ hi _ hj hij hne
    exact ⟨(h.fix _ hu).symm.trans he,(h.fix _ hv).symm.trans hf⟩
  · rintro ⟨rfl,rfl⟩
    exact hxy

private lemma Forest.absorb (h : Forest G S C p r) (hx : x ∈ C) (hy : y ∈ C)
    (hxy : G.Adj x y) (hu : ∀ i ∈ C, G.Adj i y → i = x) :
    ∃ p' r', Forest G S (C.erase y) p' r' := by
  let f := fun i => if p i = y then x else p i
  let g := fun i => if i = x then put (r x) (r y) else r i
  have hx' : x ∈ C.erase y := mem_erase.mpr ⟨hxy.ne,hx⟩
  have he (i j) (he' : p i = p j) : f i = f j := by simp only [f,he']
  refine ⟨f,g, ⟨fun _ hi => h.sub (mem_erase.mp hi).2,?_,?_,?_,?_⟩⟩
  · intro i hi
    dsimp [f]
    split
    · exact hx'
    · exact mem_erase.mpr ⟨by assumption,h.proj i hi⟩
  · intro i hi
    obtain ⟨hi,hc⟩ := mem_erase.mp hi
    simp [f,h.fix i hc,hi]
  · intro i hi j hj hij hne
    obtain ⟨hi',hj'⟩ := h.apart i hi j hj hij (fun e => hne (he i j e))
    have hn : i ≠ y := by
      intro e
      subst i
      have e' := hu j hj' hij.symm
      apply hne
      simp [f,h.fix _ hx,h.fix _ hy,e']
    have hn' : j ≠ y := by
      intro e
      subst j
      have e' := hu i hi' hij
      apply hne
      simp [f,h.fix _ hx,h.fix _ hy,e']
    exact ⟨mem_erase.mpr ⟨hn,hi'⟩,mem_erase.mpr ⟨hn',hj'⟩⟩
  intro i hi
  obtain ⟨hi,hc⟩ := mem_erase.mp hi
  by_cases hi' : i = x
  · subst i
    have e : cell S f x = cell S p x ∪ cell S p y := by
      ext j
      simp only [in_cell,mem_union,f]
      split <;> tauto
    rw [e,show g x = _ from if_pos rfl]
    exact (h.fits _ hx).join (h.fits _ hy) (h.link hxy)
  have e : cell S f i = cell S p i := by
    ext j
    simp only [in_cell,f]
    split_ifs <;> grind
  rw [e,show g i = _ from if_neg hi']
  exact h.fits _ hc

private lemma Fits.sum_degree (h : Fits G S x a) :
    (∑ i ∈ S, (nbr G S i).card) + 2 = 2 * S.card := by
  induction h with
  | one x => simp [nbr]
  | @join A B x y a b p q k ih ik =>
    have hA : ∑ i ∈ A, (nbr G (A ∪ B) i).card = (∑ i ∈ A, (nbr G A i).card) + 1 := by
      rw [sum_congr rfl (fun i hi => k.deg q.mem hi),sum_add_distrib]
      simp [p.mem]
    have hB : ∑ i ∈ B, (nbr G (A ∪ B) i).card = (∑ i ∈ B, (nbr G B i).card) + 1 := by
      rw [Finset.union_comm A B,sum_congr rfl (fun i hi => k.flip.deg p.mem hi),
        sum_add_distrib]
      simp [q.mem]
    rw [sum_union k.sep,card_union_of_disjoint k.sep,hA,hB]
    omega

private lemma Fits.tree [Fintype V] (p : Fits G univ x a) (h : G.Connected) : G.IsTree := by
  have hs := p.sum_degree
  simp only [nbr_all,card_univ,sum_deg] at hs
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨h,?_⟩
  change G.edgeSet.ncard + 1 = Nat.card V
  rw [Nat.card_eq_fintype_card]
  omega

private theorem crown_exists [Fintype V] (h : G.Connected) (hn : ¬ G.IsTree) :
    ∃ C p r, Crown G univ C p r := by
  suffices ∀ m : ℕ, ∀ {C p r}, C.card = m → Forest G univ C p r →
      ∃ D q s, Crown G univ D q s from this _ rfl (forest_first G univ)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro C p r hc f
    by_cases ht : Thick G C
    · exact ⟨_,_,_,f,ht⟩
    unfold Thick at ht
    push Not at ht
    obtain ⟨y,hy,hlt⟩ := ht
    have hne : cell univ p y ≠ univ := by
      intro he
      have hp := f.fits y hy
      rw [he] at hp
      exact hn (hp.tree h)
    have hw : ∃ w, p w ≠ y := by
      by_contra! hw
      apply hne
      ext i
      simp [cell,hw]
    obtain ⟨w,hw⟩ := hw
    obtain ⟨walk⟩ := h.preconnected y w
    obtain ⟨i,hi,j,hj,had⟩ := PartialTwoTree.walk_crosses_set
      {i | p i = y} walk (f.fix y hy) hw
    change p i = y at hi
    change p j ≠ y at hj
    obtain ⟨hi',hj'⟩ := f.apart i (mem_univ _) j (mem_univ _) had
      (by rw [hi]; exact Ne.symm hj)
    have he := (f.fix _ hi').symm.trans hi
    subst i
    have hjn : j ∈ nbr G C y := mem_filter.mpr ⟨hj',had⟩
    have hu : ∀ i ∈ C, G.Adj i y → i = j := by
      intro i hi ha
      exact (Finset.card_le_one_iff.mp (by omega : (nbr G C y).card ≤ 1))
        (mem_filter.mpr ⟨hi,ha.symm⟩) hjn
    obtain ⟨q,s,g⟩ := f.absorb hj' hy had.symm hu
    exact ih _ (by rw [← hc]; exact card_erase_lt_of_mem hy) rfl g

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S U A B C D : Finset V}
  {x y v : V} {a b : T} {p q : V → V} {r s : V → T}

private lemma Fits.prune (g : Fits G S x a) (hd : Thick G D)
    (h : ∀ i ∈ S, i ≠ x → ∀ j ∈ D, G.Adj i j → j ∈ S) :
    ∀ i ∈ S, i ∈ D → i = x := by
  induction g with
  | one => exact fun _ h _ => mem_singleton.mp h
  | @join A B x y a b t u k ih ik =>
    have hn : x ∉ B := fun he => Finset.disjoint_left.mp k.sep t.mem he
    have hz : ∀ i ∈ B, i ∈ D → i = y := by
      apply ik
      intro i hi hy j hj ha
      have he : i ≠ x := fun he => hn (he ▸ hi)
      rcases mem_union.mp (h i (mem_union_right _ hi) he j hj ha) with hj'|hj'
      · exact (hy ((k.cross _ hj' _ hi).mp ha.symm).2).elim
      exact hj'
    have hy : y ∉ D := by
      intro hyd
      have hs : nbr G D y ⊆ {x} := by
        intro j hj
        obtain ⟨hj,ha⟩ := mem_filter.mp hj
        have he : y ≠ x := fun he => hn (he ▸ u.mem)
        rcases mem_union.mp (h y (mem_union_right _ u.mem) he j hj ha) with hj'|hj'
        · exact mem_singleton.mpr ((k.cross _ hj' _ u.mem).mp ha.symm).1
        exact (ha.ne (hz _ hj' hj).symm).elim
      have h₁ := Finset.card_le_card hs
      rw [card_singleton] at h₁
      have := hd _ hyd
      omega
    intro i hi hid
    rcases mem_union.mp hi with hi|hi
    · apply ih _ i hi hid
      intro j hj hjx l hl ha
      rcases mem_union.mp (h _ (mem_union_left _ hj) hjx _ hl ha) with hl'|hl'
      · exact hl'
      exact (hjx ((k.cross _ hj _ hl').mp ha).1).elim
    · exact (hy (hz i hi hid ▸ hid)).elim

private lemma Forest.locality (g : Forest G S C p r) (hi : v ∈ S) (hv : v ∉ C)
    (hj : y ∈ S) (ha : G.Adj v y) : p y = p v := by
  by_contra he
  exact hv (g.apart _ hi _ hj ha (Ne.symm he)).1

private lemma Forest.maximal (g : Forest G S C p r) (hd : Thick G D) (hs : D ⊆ S) : D ⊆ C := by
  intro i hi
  have ht := g.proj _ (hs hi)
  have he := (g.fits _ ht).prune hd (by
    intro j hj hn l hl ha
    obtain ⟨hj,hj'⟩ := in_cell.mp hj
    have hjc : j ∉ C := fun h => hn ((g.fix _ h).symm.trans hj')
    exact in_cell.mpr ⟨hs hl, (g.locality hj hjc (hs hl) ha).trans hj'⟩)
    i (in_cell.mpr ⟨hs hi,rfl⟩) hi
  exact he.symm ▸ ht

private lemma nbr_le (G : SimpleGraph V) (i : V) (hs : C ⊆ S) : nbr G C i ⊆ nbr G S i :=
  Finset.filter_subset_filter _ hs

private lemma Crown.core_deg (g : Crown G S C p r) (hv : v ∈ C) : 2 ≤ (nbr G S v).card :=
  (g.thick v hv).trans (Finset.card_le_card (nbr_le G _ g.sub))

private lemma Forest.deg_cell (g : Forest G S C p r) (hi : v ∈ cell S p x) (hv : v ≠ x) :
    nbr G S v = nbr G (cell S p x) v := by
  obtain ⟨hi,he⟩ := in_cell.mp hi
  have hn : v ∉ C := fun h => hv ((g.fix _ h).symm.trans he)
  apply Finset.Subset.antisymm _ (nbr_le G _ cell_sub)
  intro j hj
  obtain ⟨hj,ha⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨in_cell.mpr ⟨hj,(g.locality hi hn hj ha).trans he⟩,ha⟩

private lemma Crown.end_iff (g : Crown G S C p r) (hv : v ∈ S) :
    (nbr G S v).card = 1 ↔ v ∈ ends G (cell S p (p v)) (p v) := by
  have hi : v ∈ cell S p (p v) := in_cell.mpr ⟨hv,rfl⟩
  rw [ends_iff]
  by_cases h : v = p v
  · have hc : v ∈ C := h.symm ▸ g.proj _ hv
    have := g.core_deg hc
    exact ⟨fun h' => by omega,fun h' => (h'.2.1 h).elim⟩
  rw [g.deg_cell hi h]
  exact ⟨fun h' => ⟨hi,h,h'⟩,fun h' => h'.2.2⟩

private lemma Crown.less (g : Crown G S C p r) (hv : v ∈ ends G (cell S p x) x)
    (ht : Fits G ((cell S p x).erase v) x a) :
    Crown G (S.erase v) C p (Function.update r x a) := by
  obtain ⟨h,hne,_⟩ := ends_iff.mp hv
  obtain ⟨_,he⟩ := in_cell.mp h
  have hn : v ∉ C := fun h' => hne ((g.fix _ h').symm.trans he)
  refine ⟨⟨fun i hi => mem_erase.mpr ⟨fun e => hn (e ▸ hi),g.sub hi⟩,
    fun i hi => g.proj i (mem_erase.mp hi).2, g.fix, fun i hi j hj =>
    g.apart _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2,?_⟩,g.thick⟩
  intro i hi
  have e : cell (S.erase v) p i = (cell S p i).erase v := by
    ext j
    simp only [in_cell,mem_erase]
    tauto
  rw [e]
  by_cases hi' : i = x
  · subst i
    rw [Function.update_self]
    exact ht
  have hn' : v ∉ cell S p i := fun h' => hi' ((in_cell.mp h').2.symm.trans he)
  rw [erase_eq_of_notMem hn',Function.update_of_ne hi']
  exact g.fits _ hi

private lemma Crown.delete (g : Crown G S C p r) (hv : v ∈ S) (hd : (nbr G S v).card = 1) :
    ∃ a, Trim (r (p v)) a ∧ Crown G (S.erase v) C p (Function.update r (p v) a) := by
  have he := (g.end_iff hv).mp hd
  obtain ⟨a,ht,hf⟩ := (g.fits _ (g.proj _ hv)).delete he
  exact ⟨a,ht,g.less he hf⟩

private lemma Crown.trim (g : Crown G S C p r) (hx : x ∈ C) (ht : Trim (r x) a) :
    ∃ v ∈ S, (nbr G S v).card = 1 ∧ Crown G (S.erase v) C p (Function.update r x a) := by
  obtain ⟨v,hv,hf⟩ := (g.fits _ hx).trim ht
  obtain ⟨hs,he⟩ := in_cell.mp (ends_sub hv)
  refine ⟨v,hs,(g.end_iff hs).mpr ?_,g.less hv hf⟩
  rwa [he]

end

/-! ## Transporting the core and its labels -/

section

open Finset
variable {V : Type} {G H : SimpleGraph V} {S U C D : Finset V}
  {x y : V} {p q : V → V} {r s : V → T} {f : V ≃ V}

private structure Moves (G : SimpleGraph V) (S : Finset V) (H : SimpleGraph V) (U : Finset V)
    (f : V ≃ V) : Prop where
  mem : ∀ i, i ∈ S ↔ f i ∈ U
  adj : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j ↔ H.Adj (f i) (f j)

private lemma Moves.inverse (h : Moves G S H U f) : Moves H U G S f.symm := by
  refine ⟨fun i => ?_,?_⟩
  · simpa using (h.mem (f.symm i)).symm
  intro i hi j hj
  have h₁ := (h.mem (f.symm i)).mpr (by simpa)
  have h₂ := (h.mem (f.symm j)).mpr (by simpa)
  simpa using (h.adj _ h₁ _ h₂).symm

private lemma Moves.thick (h : Moves G S H U f) (hs : C ⊆ S) (ht : Thick G C) :
    Thick H (C.image f) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have hsub : (nbr G C x).image f ⊆ nbr H (C.image f) (f x) := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem _ hy,(h.adj _ (hs hx) _ (hs hy)).mp hxy⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ f.injective] at hc
  exact (ht _ hx).trans hc

private lemma Moves.core_in (h : Moves G S H U f) (g : Crown G S C p r) (k : Crown H U D q s)
    (hx : x ∈ C) : f x ∈ D := by
  have hsub : C.image f ⊆ U := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (h.mem _).mp (g.sub hj)
  exact k.maximal (h.thick g.sub g.thick) hsub (mem_image_of_mem _ hx)

private lemma Moves.core (h : Moves G S H U f) (g : Crown G S C p r) (k : Crown H U D q s) :
    Moves G C H D f := by
  refine ⟨fun i => ⟨fun hi => h.core_in g k hi,?_⟩,fun _ hi _ hj => h.adj _ (g.sub hi) _ (g.sub hj)⟩
  intro hi
  simpa using h.inverse.core_in k g hi

private lemma Moves.site (h : Moves G S H U f) (g : Crown G S C p r) (k : Crown H U D q s)
    (hi : y ∈ cell S p x) : q (f y) = f x := by
  have hc : x ∈ C := by
    obtain ⟨hi,he⟩ := in_cell.mp hi
    exact he ▸ g.proj _ hi
  have hm := h.core g k
  apply (g.fits _ hc).propagate (P := fun i => q (f i) = f x) _ (g.fits _ hc).mem
    (k.fix _ ((hm.mem _).mp hc)) _ hi
  intro i hi j hj ha he
  by_cases hh : q (f i) = q (f j)
  · exact hh.symm.trans he
  obtain ⟨h₁,_⟩ := in_cell.mp hi
  obtain ⟨h₂,h₃⟩ := in_cell.mp hj
  have h₄ := (k.apart _ ((h.mem _).mp h₁) _ ((h.mem _).mp h₂) ((h.adj _ h₁ _ h₂).mp ha) hh).2
  rw [k.fix _ h₄]
  exact congrArg f ((g.fix _ ((hm.mem _).mpr h₄)).symm.trans h₃)

private lemma Moves.color (h : Moves G S H U f) (g : Crown G S C p r) (k : Crown H U D q s)
    (hx : x ∈ C) : r x = s (f x) := by
  have he : (cell S p x).image f = cell U q (f x) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact in_cell.mpr ⟨(h.mem _).mp (cell_sub hj),h.site g k hj⟩
    intro hi
    have h₁ := h.inverse.site k g hi
    have h₂ := (h.inverse.mem i).mp (cell_sub hi)
    exact mem_image.mpr ⟨f.symm i,in_cell.mpr ⟨h₂,by simpa using h₁⟩,f.apply_symm_apply _⟩
  have p' := (g.fits _ hx).image H f (fun _ _ _ _ h => f.injective h)
    (fun _ hi _ hj => (h.adj _ (cell_sub hi) _ (cell_sub hj)).symm)
  rw [he] at p'
  exact p'.unique (k.fits _ (h.core_in g k hx))

variable [Fintype V]

private lemma Forest.cross (g : Forest G univ C p r) (hne : p x ≠ p y) :
    G.Adj x y ↔ x = p x ∧ y = p y ∧ G.Adj (p x) (p y) := by
  constructor
  · intro h
    obtain ⟨hi,hj⟩ := g.apart x (mem_univ _) y (mem_univ _) h hne
    exact ⟨(g.fix _ hi).symm,(g.fix _ hj).symm,by rw [g.fix _ hi,g.fix _ hj]; exact h⟩
  rintro ⟨he,he',h⟩
  rwa [← he,← he'] at h

private lemma Forest.assemble (g : Forest G univ C p r) (k : Forest H univ D q s)
    (h : Moves G C H D f) (he : ∀ i ∈ C, r i = s (f i)) : Nonempty (G ≃g H) := by
  have ht (i : V) : ∃ t : V → V, i ∈ C →
      Maps G (cell univ p i) H (cell univ q (f i)) t ∧ t i = f i := by
    by_cases hi : i ∈ C
    · have h' := k.fits _ ((h.mem _).mp hi)
      rw [← he _ hi] at h'
      obtain ⟨t,ht⟩ := (g.fits _ hi).maps h'
      exact ⟨t,fun _ => ht⟩
    exact ⟨id,fun h => (hi h).elim⟩
  choose t ht' using ht
  let u := fun i => t (p i) i
  have hc (i) := g.proj i (mem_univ _)
  have hm (i) : i ∈ cell univ p (p i) := in_cell.mpr ⟨mem_univ _,rfl⟩
  have hu (i) : q (u i) = f (p i) :=
    (in_cell.mp ((ht' _ (hc i)).1.mem _ (hm i))).2
  have hinj : Function.Injective u := by
    intro i j hij
    have he' := congrArg q hij
    rw [hu,hu] at he'
    have hp := f.injective he'
    apply (ht' _ (hc i)).1.inj _ (hm i) _ (by rw [hp]; exact hm j)
    exact (show u i = t (p i) i from rfl).symm.trans
      (hij.trans (by change t (p j) j = _; rw [hp]))
  have hf (i) : u (p i) = f (p i) := by
    change t (p (p i)) (p i) = _
    rw [g.fix _ (hc i)]
    exact (ht' _ (hc i)).2
  refine ⟨⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hinj),?_⟩⟩
  intro i j
  change H.Adj (u i) (u j) ↔ G.Adj i j
  by_cases hp : p i = p j
  · have hj : j ∈ cell univ p (p i) := by rw [hp]; exact hm j
    change H.Adj (t (p i) i) (t (p j) j) ↔ _
    rw [← hp]
    exact (ht' _ (hc i)).1.adj _ (hm i) _ hj
  have hn : q (u i) ≠ q (u j) := by rw [hu,hu]; exact fun h => hp (f.injective h)
  rw [g.cross hp,k.cross hn,hu,hu,← h.adj _ (hc i) _ (hc j),← hf,← hf,
    hinj.eq_iff,hinj.eq_iff]

private lemma MatchDeck.moves {σ : V ≃ V} (h : MatchDeck G H σ) (v : V) :
    ∃ f : V ≃ V, Moves G (univ.erase v) H (univ.erase (σ v)) f := by
  obtain ⟨f,hf,ha⟩ := h.2 v
  refine ⟨f,fun i => ?_,fun i hi j hj =>
    ha i (mem_univ _) (mem_erase.mp hi).1 j (mem_univ _) (mem_erase.mp hj).1⟩
  simp [← hf]

private def Align (G : SimpleGraph V) (C : Finset V) (r : V → T)
    (H : SimpleGraph V) (D : Finset V) (s : V → T) : Prop :=
  ∃ f, Moves G C H D f ∧ ∀ x ∈ C, r x = s (f x)

private def Lowers (G : SimpleGraph V) (C : Finset V) (r : V → T)
    (H : SimpleGraph V) (D : Finset V) (s : V → T) : Prop :=
  ∀ x ∈ C, ∀ a, Trim (r x) a →
    ∃ y ∈ D, ∃ b, Trim (s y) b ∧
      Align G C (Function.update r x a) H D (Function.update s y b)

private lemma MatchDeck.lowers {σ : V ≃ V} (h : MatchDeck G H σ)
    (g : Crown G univ C p r) (k : Crown H univ D q s) : Lowers G C r H D s := by
  intro x hx a ht
  obtain ⟨v,_,hd,g'⟩ := g.trim hx ht
  have hd' : (nbr H univ (σ v)).card = 1 := by rwa [nbr_all,← h.1,← nbr_all]
  obtain ⟨b,hb,k'⟩ := k.delete (mem_univ _) hd'
  obtain ⟨f,hf⟩ := h.moves v
  exact ⟨_,k.proj _ (mem_univ _),_,hb,_,hf.core g' k',fun _ hi => hf.color g' k' hi⟩

private def labels (C : Finset V) (r : V → T) := C.val.map r

omit [Fintype V] in
private lemma Align.labels_eq (h : Align G C r H D s) : labels C r = labels D s := by
  obtain ⟨f,hf,he⟩ := h
  have hd : C.map f.toEmbedding = D := by
    ext i
    rw [mem_map]
    exact ⟨by rintro ⟨j,hj,rfl⟩; exact (hf.mem _).mp hj, fun hi =>
      ⟨f.symm i,(hf.mem _).mpr (by simpa),f.apply_symm_apply _⟩⟩
  rw [labels,labels,← hd, Finset.map_val,Multiset.map_map]
  exact Multiset.map_congr rfl (fun i hi => he i hi)

private lemma Align.iso (h : Align G C r H D s) (g : Crown G univ C p r)
    (k : Crown H univ D q s) : Nonempty (G ≃g H) := by
  obtain ⟨_,hm,he⟩ := h
  exact g.toForest.assemble k.toForest hm he

end

/-! ## Recovering the multiset of labels -/

section

open Multiset
variable {V : Type} {G H : SimpleGraph V} {C D : Finset V} {p q : V → V}
  {r s : V → T} {a b c d : T}

private lemma mem_labels : a ∈ labels C r ↔ ∃ x ∈ C, r x = a := by
  simp [labels]

private lemma labels_update {x : V} (hx : x ∈ C) :
    labels C (Function.update r x a) = a ::ₘ labels (C.erase x) r := by
  have he : C.val = x ::ₘ (C.erase x).val := by
    rw [Finset.erase_val,Multiset.cons_erase (show x ∈ C.val from hx)]
  unfold labels
  rw [he, map_cons,Function.update_self]
  congr 1
  exact map_congr rfl (fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)

private lemma labels_cons {x : V} (hx : x ∈ C) : labels C r = r x ::ₘ labels (C.erase x) r := by
  simpa using (labels_update (r := r) (a := r x) hx)

private def Shave (A B : Multiset T) : Prop :=
  ∃ u v s, A = u ::ₘ s ∧ Trim u v ∧ B = v ::ₘ s

private def SameShave (A B : Multiset T) : Prop := ∀ s, Shave A s ↔ Shave B s

variable {A B F L : Multiset T}

private lemma lowers_shave (h : Lowers G C r H D s) (ht : Shave (labels C r) F) :
    Shave (labels D s) F := by
  obtain ⟨u,v,t,he,hu,rfl⟩ := ht
  obtain ⟨x,hx,rfl⟩ := mem_labels.mp (show u ∈ labels C r by rw [he]; simp)
  obtain ⟨y,hy,w,hw,hh⟩ := h x hx v hu
  have e := hh.labels_eq
  rw [labels_update hx,labels_update hy] at e
  rw [labels_cons hx,cons_inj_right] at he
  exact ⟨s y,w,_,labels_cons hy,hw,he ▸ e⟩

private lemma Shave.lower (h : Shave A B) (x : T) : count x A ≤ count x B + 1 := by
  obtain ⟨u,v,s,rfl,_,rfl⟩ := h
  rw [count_cons,count_cons]
  split_ifs <;> omega

private lemma Shave.source (h : Shave A B) (hx : a ∈ B) : a ∈ A ∨ ∃ u ∈ A, mass a < mass u := by
  obtain ⟨u,v,s,rfl,ht,rfl⟩ := h
  rcases mem_cons.mp hx with rfl|hx
  · exact .inr ⟨u,mem_cons_self _ _,by rw [ht.order]; omega⟩
  exact .inl (mem_cons.mpr (.inr hx))

private lemma Shave.tight (h : Shave (a ::ₘ A) B) (he : count a B = count a A) :
    ∃ b, Trim a b ∧ B = b ::ₘ A := by
  obtain ⟨u,v,s,hu,ht,rfl⟩ := h
  by_cases h : a = u
  · subst u
    rw [cons_inj_right] at hu
    exact ⟨_,ht,by rw [hu]⟩
  have hc := congrArg (count a) hu
  simp [h] at hc
  rw [count_cons] at he
  split at he <;> omega

private lemma SameShave.rev (h : SameShave A B) : SameShave B A := fun _ => (h _).symm

private lemma SameShave.count_le (h : SameShave (a ::ₘ A) (a ::ₘ B)) (ha : a ≠ tip) :
    count a B ≤ count a A := by
  obtain ⟨v,hv⟩ := exists_trim ha
  have hn : a ≠ v := by
    intro he
    have := hv.order
    rw [he] at this
    omega
  have he := ((h (v ::ₘ A)).mp ⟨_,_,_,rfl,hv,rfl⟩).lower a
  simpa [hn] using he

private lemma SameShave.change (h : SameShave (a ::ₘ A) (a ::ₘ B)) (ht : Trim a b) :
    ∃ v, Trim a v ∧ b ::ₘ A = v ::ₘ B := by
  have h₁ := le_antisymm (h.rev.count_le ht.ne) (h.count_le ht.ne)
  have hn : a ≠ b := by
    intro he
    have := ht.order
    rw [he] at this
    omega
  apply ((h (b ::ₘ A)).mp ⟨_,_,_,rfl,ht,rfl⟩).tight
  simp [hn,h₁]

private lemma SameShave.le (h : SameShave (a ::ₘ A) (a ::ₘ B)) (ha : a ≠ tip) : A ≤ B := by
  apply le_iff_count.mpr
  intro x
  by_cases hx : Trim a x
  · obtain ⟨v,_,he⟩ := h.change hx
    have hc := congrArg (count x) he
    simp at hc
    rw [count_cons] at hc
    split at hc <;> omega
  obtain ⟨b,hb⟩ := exists_trim ha
  obtain ⟨v,hv,he⟩ := h.change hb
  have he' := congrArg (count x) he
  have hn : x ≠ v := by rintro rfl; contradiction
  have hn' : x ≠ b := by rintro rfl; contradiction
  simpa [hn,hn'] using he'.le

private lemma SameShave.common (h : SameShave A B) (ha : a ∈ A) (hb : a ∈ B) (hn : a ≠ tip) :
    A = B := by
  rw [← cons_erase ha,← cons_erase hb] at h ⊢
  rw [le_antisymm (h.le hn) (h.rev.le hn)]

private def Many (C : Finset V) (r : V → T) := ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ r i ≠ tip ∧ r j ≠ tip

private lemma Many.other {i : V} (h : Many C r) : ∃ j ∈ C, j ≠ i ∧ r j ≠ tip := by
  obtain ⟨j,hj,k,hk,hne,hn,hm⟩ := h
  by_cases he : j = i
  · subst j
    exact ⟨k,hk,Ne.symm hne,hm⟩
  exact ⟨j,hj,he,hn⟩

private lemma many_maximal (h : SameShave (labels C r) B) (hm : Many C r)
    (ha : a ∈ labels C r) (hn : a ≠ tip) (hb : ∀ u ∈ B, mass u ≤ mass a) :
    labels C r = B := by
  obtain ⟨x,hx,rfl⟩ := mem_labels.mp ha
  obtain ⟨y,hy,hne,hy'⟩ := hm.other (i := x)
  obtain ⟨v,hv⟩ := exists_trim hy'
  have hs : Shave (labels C r) (v ::ₘ labels (C.erase y) r) :=
    ⟨_,_,_,labels_cons hy,hv,rfl⟩
  have hmem : r x ∈ v ::ₘ labels (C.erase y) r :=
    mem_cons.mpr (.inr (mem_labels.mpr ⟨x,Finset.mem_erase.mpr ⟨Ne.symm hne,hx⟩,rfl⟩))
  rcases ((h _).mp hs).source hmem with hc|⟨u,hu,he⟩
  · exact h.common (mem_labels.mpr ⟨_,hx,rfl⟩) hc hn
  exact (he.not_ge (hb _ hu)).elim

private lemma many_labels (h : Lowers G C r H D s) (h' : Lowers H D s G C r)
    (hr : Many C r) (hs : Many D s) : labels C r = labels D s := by
  have ht : SameShave (labels C r) (labels D s) := fun _ => ⟨lowers_shave h,lowers_shave h'⟩
  let w := (labels C r + labels D s).toFinset
  obtain ⟨i,hi,_,hn⟩ := hr.other (i := (Classical.choose hr))
  have hw : r i ∈ w := mem_toFinset.mpr (mem_add.mpr (.inl (mem_labels.mpr ⟨_,hi,rfl⟩)))
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image w mass ⟨_,hw⟩
  have he : a ≠ tip := by
    have := hmax _ hw
    have h' := mass_gt hn
    rintro rfl
    rw [mass_tip] at this
    omega
  rcases mem_add.mp (mem_toFinset.mp ha) with ha|ha
  · exact many_maximal ht hr ha he (fun u hu => hmax _ (mem_toFinset.mpr (mem_add.mpr (.inr hu))))
  exact (many_maximal ht.rev hs ha he (fun u hu => hmax _ (mem_toFinset.mpr (mem_add.mpr (.inl hu))))).symm

end

/-! ## One occupied site -/

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S C D : Finset V}
  {x y i j : V} {p q : V → V} {r s : V → T} {a b : T} {f : V ≃ V}

private structure Solo (C : Finset V) (r : V → T) (x : V) : Prop where
  mem : x ∈ C
  active : r x ≠ tip
  only : ∀ i ∈ C, i ≠ x → r i = tip

private lemma solo_of_not_many (h : ¬ Many C r) (hx : x ∈ C) (hn : r x ≠ tip) : Solo C r x := by
  refine ⟨hx,hn,?_⟩
  intro i hi he
  exact Classical.byContradiction fun h' => h ⟨i,hi,x,hx,he,h',hn⟩

private lemma Solo.same (hr : Solo C r x) (hs : Solo D s y) (hm : Moves G C H D f)
    (he : ∀ i ∈ C, Function.update r x a i = Function.update s y b (f i)) :
    a = b ∧ (a ≠ tip → f x = y) := by
  have h₁ := he x hr.mem
  rw [Function.update_self] at h₁
  by_cases hx : f x = y
  · rw [hx,Function.update_self] at h₁
    exact ⟨h₁,fun _ => hx⟩
  rw [Function.update_of_ne hx,hs.only _ ((hm.mem _).mp hr.mem) hx] at h₁
  have hn : f.symm y ≠ x := fun h => hx (f.symm_apply_eq.mp h).symm
  have hmem : f.symm y ∈ C := (hm.mem _).mpr (by simpa using hs.mem)
  have h₂ := he _ hmem
  rw [Function.update_of_ne hn,hr.only _ hmem hn,f.apply_symm_apply,Function.update_self] at h₂
  exact ⟨h₁.trans h₂,fun h => (h h₁).elim⟩

private lemma Solo.trim_le (hr : Solo C r x) (hs : Solo D s y) (h : Lowers G C r H D s)
    (ht : Trim (r x) a) : Trim (s y) a := by
  obtain ⟨z,hz,b,hb,f,hm,he⟩ := h _ hr.mem _ ht
  have hzy : z = y := Classical.byContradiction (fun hn => hb.ne (hs.only _ hz hn))
  subst z
  rwa [(hr.same hs hm he).1]

private lemma Solo.align (hr : Solo C r x) (hs : Solo D s y) (h : Lowers G C r H D s)
    (h' : Lowers H D s G C r) (het : tips (r x) = tips (s y)) :
    Align G C r H D s ∨ (r x = up tip ∧ s y = up tip) := by
  obtain ⟨a,ha⟩ := exists_trim hr.active
  have hb := hr.trim_le hs h ha
  have hc : r x = s y := rooted_reconstruction
    (fun _ => ⟨hr.trim_le hs h, hs.trim_le hr h'⟩) (ha.order.trans hb.order.symm) het
  by_cases ht : a = tip
  · subst a
    have he := ha.order
    rw [mass_tip] at he
    exact .inr ⟨mass_two he,hc.symm.trans (mass_two he)⟩
  obtain ⟨z,hz,b,hb,f,hm,he⟩ := h _ hr.mem _ ha
  have hzy : z = y := Classical.byContradiction (fun hn => hb.ne (hs.only _ hz hn))
  subst z
  have hf := (hr.same hs hm he).2 ht
  refine .inl ⟨f,hm,?_⟩
  intro i hi
  by_cases he' : i = x
  · rwa [he',hf]
  rw [hr.only _ hi he', hs.only _ ((hm.mem _).mp hi) (by rw [← hf]; exact f.injective.ne he')]

private lemma Crown.off_root (g : Crown G S C p r) (hv : i ∈ S) (hd : (nbr G S i).card = 1) :
    r (p i) ≠ tip := by
  obtain ⟨_,ht,_⟩ := g.delete hv hd
  exact ht.ne

private lemma Crown.locate (g : Crown G S C p r) (hr : Solo C r x)
    (hi : i ∈ S) (hd : (nbr G S i).card = 1) : p i = x :=
  Classical.byContradiction fun hn => g.off_root hi hd (hr.only _ (g.proj _ hi) hn)

private lemma Crown.solo_tips (g : Crown G S C p r) (hr : Solo C r x) :
    (S.filter fun i => (nbr G S i).card = 1).card = tips (r x) := by
  have he : S.filter (fun i => (nbr G S i).card = 1) = ends G (cell S p x) x := by
    ext i
    rw [mem_filter]
    constructor
    · rintro ⟨hi,hd⟩
      have h := (g.end_iff hi).mp hd
      rwa [g.locate hr hi hd] at h
    intro hi
    obtain ⟨hv,hx⟩ := in_cell.mp (ends_sub hi)
    exact ⟨hv,(g.end_iff hv).mpr (by rwa [hx])⟩
  rw [he,(g.fits _ hr.mem).tips,if_neg hr.active]

private lemma Crown.has_leaf (g : Crown G S C p r) (hx : x ∈ C) (hn : r x ≠ tip) :
    ∃ i ∈ S, (nbr G S i).card = 1 ∧ p i = x := by
  obtain ⟨a,ht⟩ := exists_trim hn
  obtain ⟨i,hi,_⟩ := (g.fits _ hx).trim ht
  obtain ⟨hv,hp⟩ := in_cell.mp (ends_sub hi)
  exact ⟨_,hv,(g.end_iff hv).mpr (by rwa [hp]),hp⟩

variable [Fintype V] {σ : V ≃ V}

private lemma MatchDeck.solo (h : MatchDeck G H σ) (g : Crown G univ C p r)
    (k : Crown H univ D q s) (hr : Solo C r x) (hs : Solo D s y) :
    Nonempty (G ≃g H) ∨ (r x = up tip ∧ s y = up tip) := by
  have het : LeafRec.tips (r x) = LeafRec.tips (s y) := by
    rw [← g.solo_tips hr,← k.solo_tips hs]
    exact Finset.card_equiv σ (by intro i; simp only [mem_filter,mem_univ,nbr_all,h.1 i])
  exact (hr.align hs (h.lowers g k) (h.symm.lowers k g) het).imp_left fun ha => ha.iso g k

end

/-! ## Excluding a discrepancy in the number of occupied sites -/

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S C D : Finset V}
  {x y i j : V} {p q : V → V} {r s : V → T} {a b : T} {f : V ≃ V}

/-- If one side has just one decorated site, a second proposed solution with
several decorated sites can only have single leaves at them. -/
private lemma many_solo_small (h : Lowers G C r H D s) (hr : Many C r) (hs : Solo D s y)
    (hx : x ∈ C) : mass (r x) ≤ 2 := by
  by_cases hn : r x = tip
  · simp [hn]
  obtain ⟨a,ha⟩ := exists_trim hn
  obtain ⟨j,hj,b,hb,f,hm,he⟩ := h x hx a ha
  have hj' : j = y := Classical.byContradiction fun h' => hb.ne (hs.only _ hj h')
  subst j
  obtain ⟨i,hi,hix,hi'⟩ := hr.other (i := x)
  have hiy : f i = y := by
    by_contra hne
    have hf := he i hi
    rw [Function.update_of_ne hix, Function.update_of_ne hne,hs.only _ ((hm.mem _).mp hi) hne] at hf
    exact hi' hf
  have hxy : f x ≠ y := by rw [← hiy]; exact f.injective.ne hix.symm
  have hf := he x hx
  rw [Function.update_self, Function.update_of_ne hxy,hs.only _ ((hm.mem _).mp hx) hxy] at hf
  rw [ha.order,hf,mass_tip]

private lemma small_after (h : Lowers H D s G C r) (hs : Solo D s y)
    (hr : ∀ i ∈ C, mass (r i) ≤ 2) : mass (s y) ≤ 3 := by
  obtain ⟨a,ha⟩ := exists_trim hs.active
  obtain ⟨i,hi,b,hb,f,hm,he⟩ := h _ hs.mem _ ha
  have h₁ := he _ hs.mem
  rw [Function.update_self] at h₁
  have h₂ : mass a ≤ 2 := by
    rw [h₁]
    by_cases hi' : f y = i
    · rw [hi',Function.update_self]
      have := hr i hi
      have := hb.order
      omega
    rw [Function.update_of_ne hi']
    exact hr _ ((hm.mem _).mp hs.mem)
  rw [ha.order]
  omega

private lemma Crown.leaf_off (g : Crown G S C p r) (hv : (nbr G S i).card = 1) : i ∉ C := by
  intro h
  have := g.core_deg h
  omega

private lemma two_cell_contra (g : Crown G S C p r) (hi : i ∈ S) (hj : j ∈ S)
    (hdi : (nbr G S i).card = 1) (hdj : (nbr G S j).card = 1)
    (he : p i = p j) (hne : i ≠ j) (hm : mass (r (p i)) ≤ 2) : False := by
  have ha := g.proj _ hi
  have hn : p i ≠ i := fun h => g.leaf_off hdi (h ▸ ha)
  have hn' : p i ≠ j := fun h => g.leaf_off hdj (h ▸ ha)
  have hs : {p i,i,j} ⊆ cell S p (p i) := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact (g.fits _ ha).mem
    · exact in_cell.mpr ⟨hi,rfl⟩
    exact in_cell.mpr ⟨hj,he.symm⟩
  have hc := card_le_card hs
  rw [(g.fits _ ha).card,card_insert_of_notMem (by simp [hn,hn']),card_pair hne] at hc
  omega

private lemma near_only (g : Crown G S C p r) (h : Solo C r x) (hs : mass (r x) ≤ 3)
    (hi : i ∈ S) (hj : j ∈ S) (hdi : (nbr G S i).card = 1) (hdj : (nbr G S j).card = 1)
    (hne : i ≠ j) : G.Adj x i ∧ G.Adj x j := by
  have h₁ := g.locate h hi hdi
  have h₂ := g.locate h hj hdj
  have hn : x ≠ i := fun he => g.leaf_off hdi (he ▸ h.mem)
  have hn' : x ≠ j := fun he => g.leaf_off hdj (he ▸ h.mem)
  have hk := g.fits _ h.mem
  have hm : cell S p x = {x,i,j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · exact hk.mem
      · exact in_cell.mpr ⟨hi,h₁⟩
      exact in_cell.mpr ⟨hj,h₂⟩
    rw [hk.card,card_insert_of_notMem (by simp [hn,hn']),card_pair hne]
    exact hs
  have aux (v : V) (hv : v ∈ cell S p x) (hv' : v ≠ x) : G.Adj x v := by
    have hg : ∀ w ∈ cell S p x, w ≠ x → (nbr G S w).card = 1 := by
      intro w hw hw'
      rw [hm,mem_insert,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · contradiction
      · exact hdi
      · exact hdj
    have hp := hk.propagate (P := fun w => w = x ∨ G.Adj x w) (by
      intro u hu w hw ha huh
      rcases huh with rfl | ha'
      · exact .inr ha
      have he : w = x := card_le_one_iff.mp (hg u hu ha'.ne').le
        (mem_filter.mpr ⟨cell_sub hw,ha⟩) (mem_filter.mpr ⟨g.sub h.mem,ha'.symm⟩)
      exact .inl he) hk.mem (.inl rfl) v hv
    exact hp.resolve_left hv'
  exact ⟨aux i (in_cell.mpr ⟨hi,h₁⟩) hn.symm, aux j (in_cell.mpr ⟨hj,h₂⟩) hn'.symm⟩

variable [Fintype V]

private lemma agree_leaf (h : Agree H (G.comap f) univ y) (hc : G.Connected)
    (hi : (nbr H univ i).card = 1) (ha : H.Adj y i) :
    (nbr G univ (f i)).card = 1 ∧ G.Adj (f i) (f y) := by
  have : Nontrivial V := ⟨y,i,ha.ne⟩
  have he : ∀ j, G.Adj (f i) j → j = f y := by
    intro j hj
    obtain ⟨w,rfl⟩ := f.surjective j
    by_cases hw : w = y
    · rw [hw]
    have hw' := (h i (mem_univ _) ha.ne' w (mem_univ _) hw).mpr hj
    exact congrArg f (card_le_one_iff.mp hi.le (mem_filter.mpr ⟨mem_univ _,hw'⟩)
      (mem_filter.mpr ⟨mem_univ _,ha.symm⟩))
  obtain ⟨j,hj⟩ := hc.preconnected.exists_adj_of_nontrivial (f i)
  have hy := (he j hj) ▸ hj
  refine ⟨Finset.card_eq_one.mpr ⟨f y,?_⟩,hy⟩
  ext z
  rw [nbr,mem_filter,mem_singleton]
  exact ⟨fun h' => he _ h'.2,fun e => ⟨mem_univ _,e.symm ▸ hy⟩⟩

private lemma MatchDeck.mixed {σ : V ≃ V} (h : MatchDeck G H σ) (hc : G.Connected)
    (g : Crown G univ C p r) (k : Crown H univ D q s)
    (hr : Many C r) (hs : Solo D s y) : False := by
  have hm := fun x (hx : x ∈ C) => many_solo_small (h.lowers g k) hr hs hx
  have hn := small_after (h.symm.lowers k g) hs hm
  obtain ⟨i,hi,j,hj,hne,h₁,h₂⟩ := hr
  obtain ⟨u,_,hu,hu'⟩ := g.has_leaf hi h₁
  obtain ⟨v,_,hv,hv'⟩ := g.has_leaf hj h₂
  have huv : σ u ≠ σ v := by
    intro he
    have e := σ.injective he
    exact hne (hu'.symm.trans ((congrArg p e).trans hv'))
  have h₃ : (nbr H univ (σ u)).card = 1 := by rwa [nbr_all,← h.1,← nbr_all]
  have h₄ : (nbr H univ (σ v)).card = 1 := by rwa [nbr_all,← h.1,← nbr_all]
  obtain ⟨ha,hb⟩ := near_only k hs hn (mem_univ _) (mem_univ _) h₃ h₄ huv
  obtain ⟨f,_,hf⟩ := h.symm.2 y
  obtain ⟨h₅,h₆⟩ := agree_leaf hf hc h₃ ha
  obtain ⟨h₇,h₈⟩ := agree_leaf hf hc h₄ hb
  have he := g.locality (mem_univ _) (g.leaf_off h₅) (mem_univ _) h₆
  have he' := g.locality (mem_univ _) (g.leaf_off h₇) (mem_univ _) h₈
  exact two_cell_contra g (mem_univ _) (mem_univ _) h₅ h₇ (he.symm.trans he')
    (f.injective.ne huv) (hm _ (g.proj _ (mem_univ _)))

end

/-! ## Exchanges forced by the leaf cards -/

section

open Finset
variable {V : Type} {G H : SimpleGraph V} {C D : Finset V}
  {x y : V} {p q : V → V} {r s : V → T} {a b : T}

private lemma restored (r : V → T) (hx : x ∈ C) (a : T) :
    r x ::ₘ labels C (Function.update r x a) = a ::ₘ labels C r := by
  rw [labels_update hx,labels_cons hx (r := r),Multiset.cons_swap]

private lemma restore_color (h : labels C r = labels D s) (hx : x ∈ C) (hy : y ∈ D)
    (ht : Trim (r x) a) (he : Align G C (Function.update r x a) H D (Function.update s y b)) :
    r x = s y ∧ a = b := by
  have e := restored r hx a
  rw [he.labels_eq,h] at e
  have e' : {r x,b} = ({s y,a} : Multiset T) := by
    refine add_right_cancel (show ({r x,b} : Multiset T) + labels D s = {s y,a} + labels D s from ?_)
    have e₁ := restored s hy b
    change (r x ::ₘ ({b} : Multiset T)) + labels D s = (s y ::ₘ ({a} : Multiset T)) + labels D s
    simp only [Multiset.cons_add, Multiset.singleton_add]
    rw [← e₁, Multiset.cons_swap (r x),e]
  have hn : r x ≠ a := by
    intro h'
    have := ht.order
    rw [h'] at this
    omega
  have hc : r x = s y := by
    have hh : r x ∈ ({s y,a} : Multiset T) := e' ▸ (by simp : r x ∈ ({r x,b} : Multiset T))
    simpa [hn] using hh
  rw [hc] at e'
  exact ⟨hc,by simpa [eq_comm] using e'⟩

private def Exchange (G : SimpleGraph V) (C : Finset V) (r : V → T)
    (H : SimpleGraph V) (D : Finset V) (s : V → T) : Prop :=
  ∀ x ∈ C, ∀ a, Trim (r x) a → ∃ y ∈ C, y ≠ x ∧ r y = a ∧ ∃ f : V ≃ V,
    Moves G C H D f ∧ s (f x) = r y ∧ s (f y) = r x ∧
      ∀ i ∈ C, i ≠ x → i ≠ y → s (f i) = r i

private lemma exchange_of_diff (h : Lowers G C r H D s) (hl : labels C r = labels D s)
    (hn : ¬ Align G C r H D s) : Exchange G C r H D s := by
  intro x hx a ha
  obtain ⟨y,hy,b,hb,he⟩ := h _ hx _ ha
  obtain ⟨hxy,rfl⟩ := restore_color hl hx hy ha he
  obtain ⟨f,hf,he⟩ := he
  have hne : f x ≠ y := by
    intro e
    apply hn
    refine ⟨f,hf,?_⟩
    intro i hi
    by_cases hix : i = x
    · rwa [hix,e]
    have hiy : f i ≠ y := by rw [← e]; exact f.injective.ne hix
    simpa only [Function.update_of_ne hix,Function.update_of_ne hiy] using he i hi
  have hz : f.symm y ∈ C := (hf.mem _).mpr (by simpa using hy)
  have hzx : f.symm y ≠ x := fun e => hne (f.symm_apply_eq.mp e).symm
  have h₁ := he _ hz
  rw [Function.update_of_ne hzx, f.apply_symm_apply,Function.update_self] at h₁
  refine ⟨_,hz,hzx,h₁,f,hf,?_,by rw [f.apply_symm_apply,hxy],?_⟩
  · have h₂ := he _ hx
    rw [Function.update_self,Function.update_of_ne hne] at h₂
    exact h₂.symm.trans h₁.symm
  intro i hi hix hiz
  have hiy : f i ≠ y := fun e => hiz (f.eq_symm_apply.mpr e)
  simpa only [Function.update_of_ne hix,Function.update_of_ne hiy] using (he i hi).symm

private lemma Exchange.simple (h : Exchange G C r H D s) (hv : ∃ i ∈ C, r i ≠ tip) :
    ∃ i ∈ C, r i = up tip := by
  let U := C.filter fun i => r i ≠ tip
  obtain ⟨i,hi,hne⟩ := hv
  have hu : U.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hne⟩⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image U (fun z => mass (r z)) hu
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  obtain ⟨a,ht⟩ := exists_trim hn
  obtain ⟨y,hy,_,he,_⟩ := h _ hj _ ht
  have hm := ht.order
  have he' : a = tip := by
    by_contra ha
    have h' := hmin y (mem_filter.mpr ⟨hy,by rwa [he]⟩)
    rw [he] at h'
    omega
  rw [he',mass_tip] at hm
  exact ⟨_,hj,mass_two hm⟩

variable [Fintype V]

private theorem residual (hn : 5 ≤ Fintype.card V) (hd : SameDeck G H)
    (hg : G.Connected) (hh : H.Connected)
    (hv : ∃ v : V, (G.neighborSet v).ncard = 1)
    (hnon : ¬ Nonempty (G ≃g H)) :
    ∃ C D p q r s, Crown G univ C p r ∧ Crown H univ D q s ∧
      labels C r = labels D s ∧ Exchange G C r H D s ∧ Exchange H D s G C r ∧
      (∃ i ∈ C, r i = up tip) ∧
      ((∃ x y, Solo C r x ∧ Solo D s y ∧ r x = up tip ∧ s y = up tip) ∨
       (Many C r ∧ Many D s)) := by
  have hn' : ¬ G.IsTree := fun h => hnon (tree_reconstruction hn h hh hd)
  have hn'' : ¬ H.IsTree := by
    intro h
    obtain ⟨σ,hσ⟩ := hd
    have he := edges_eq (by omega) σ hσ
    apply hn'
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hg,?_⟩
    change G.edgeSet.ncard + 1 = _
    rw [he]
    exact (SimpleGraph.isTree_iff_connected_and_card.mp h).2
  obtain ⟨C,p,r,g⟩ := crown_exists hg hn'
  obtain ⟨D,q,s,k⟩ := crown_exists hh hn''
  obtain ⟨σ,h⟩ := match_deck (by omega) hd
  obtain ⟨v,hv⟩ := hv
  have hr := g.off_root (mem_univ v) ((nbr_all _ _).trans hv)
  have hs := k.off_root (mem_univ (σ v)) ((nbr_all _ _).trans ((h.1 v).symm.trans hv))
  have gx := g.proj _ (mem_univ v)
  have ky := k.proj _ (mem_univ (σ v))
  have h₁ := h.lowers g k
  have h₂ := h.symm.lowers k g
  have main : labels C r = labels D s ∧
      ((∃ x y, Solo C r x ∧ Solo D s y ∧ r x = up tip ∧ s y = up tip) ∨
       (Many C r ∧ Many D s)) := by
    by_cases hm : Many C r
    · by_cases hm' : Many D s
      · exact ⟨many_labels h₁ h₂ hm hm',.inr ⟨hm,hm'⟩⟩
      exact (h.mixed hg g k hm (solo_of_not_many hm' ky hs)).elim
    have hgr := solo_of_not_many hm gx hr
    by_cases hm' : Many D s
    · exact (h.symm.mixed hh k g hm' hgr).elim
    have hks := solo_of_not_many hm' ky hs
    obtain ⟨he,he'⟩ := (h.solo g k hgr hks).resolve_left hnon
    refine ⟨?_,.inl ⟨_,_,hgr,hks,he,he'⟩⟩
    have ht : Trim (r (p v)) tip := he.symm ▸ (Trim.last tip : Trim (up tip) tip)
    obtain ⟨j,hj,b,hb,e⟩ := h₁ _ gx _ ht
    have hj' : j = q (σ v) := Classical.byContradiction fun hj' => hb.ne (hks.only _ hj hj')
    subst j
    have heq : b = tip := mass_one (by
      have he'' := hb.order
      rw [he',mass_up,mass_tip] at he''
      omega)
    subst b
    apply Multiset.cons_inj_right tip |>.mp
    rw [← restored r gx,← restored s ky,he,he',e.labels_eq]
  have he := exchange_of_diff h₁ main.1 (fun e => hnon (e.iso g k))
  have he' := exchange_of_diff h₂ main.1.symm (fun e =>
    hnon ⟨(e.iso k g).some.symm⟩)
  exact ⟨_,_,_,_,_,_,g,k,main.1,he,he',he.simple ⟨_,gx,hr⟩,main.2⟩

end

/-! ## Counting placements of proper patterns with a distinguished leaf -/

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ : V ≃ V}
  {A B S : Finset V} {u l : V}

private def tally (P : (V ≃ V) → Prop) := ∑ f, if P f then 1 else (0 : ℕ)

private lemma tally_equiv {P Q : (V ≃ V) → Prop} (e : (V ≃ V) ≃ (V ≃ V))
    (h : ∀ f, P f ↔ Q (e f)) : tally P = tally Q := by
  unfold tally
  exact Fintype.sum_equiv e _ _ (fun f => by simp only [h f])

private def Concord (G H : SimpleGraph V) (S : Finset V) (f g : V ≃ V) :=
  ∀ i ∈ S, ∀ j ∈ S, (G.Adj (f i) (f j) ↔ H.Adj (g i) (g j))

omit [Fintype V] in
private lemma Concord.sub {f g : V ≃ V} (h : Concord G H S f g) (ha : A ⊆ S) :
    Concord G H A f g := fun i hi j hj => h i (ha hi) j (ha hj)

private lemma MatchDeck.extend (hd : MatchDeck G H σ) (w : V) :
    ∃ E : (V ≃ V) ≃ (V ≃ V), ∀ f, E f w = σ (f w) ∧
      ∀ i, i ≠ w → ∀ j, j ≠ w → (G.Adj (f i) (f j) ↔ H.Adj (E f i) (E f j)) := by
  choose e he hk using hd.2
  let F := fun f : V ≃ V => f.trans (e (f w))
  have hw (f : V ≃ V) : F f w = σ (f w) := he _
  have hi : Function.Injective F := by
    intro f g h
    have hh := congrArg (fun q : V ≃ V => q w) h
    change F f w = F g w at hh
    rw [hw,hw] at hh
    have hx := σ.injective hh
    change f.trans (e (f w)) = g.trans (e (g w)) at h
    rw [hx] at h
    exact Equiv.ext fun x => (e (g w)).injective (congrArg (fun q : V ≃ V => q x) h)
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp hi),?_⟩
  intro f
  refine ⟨hw f,?_⟩
  intro i hi' j hj'
  exact hk (f w) (f i) (mem_univ _) (f.injective.ne hi') (f j) (mem_univ _) (f.injective.ne hj')

private lemma MatchDeck.raw (hd : MatchDeck G H σ) (hs : S ≠ univ) {P Q : (V ≃ V) → Prop}
    (hp : ∀ f g, Concord G H S f g → (P f ↔ Q g)) : tally P = tally Q := by
  obtain ⟨w,hw⟩ : ∃ w, w ∉ S := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  obtain ⟨e,he⟩ := hd.extend w
  exact tally_equiv e fun f => hp _ _ (fun i hi j hj => (he f).2 i
    (fun he => hw (he ▸ hi)) j (fun he => hw (he ▸ hj)))

private def Omit (S : Finset V) (u : V) (f : V ≃ V) := ∀ i ∈ S, f i ≠ u

private lemma MatchDeck.avoiding (hd : MatchDeck G H σ) (S : Finset V) (u : V)
    {P Q : (V ≃ V) → Prop} (hp : ∀ f g, Concord G H S f g → (P f ↔ Q g)) :
    tally (fun f => P f ∧ Omit S u f) = tally (fun f => Q f ∧ Omit S (σ u) f) := by
  obtain ⟨e,he,hk⟩ := hd.2 u
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun f => f.trans e, fun f => f.trans e.symm, by intro f; ext; simp, by intro f; ext; simp⟩
  apply tally_equiv E
  intro f
  have h (i : V) : (E f i = σ u) ↔ f i = u := by
    change e (f i) = _ ↔ _
    rw [← he,e.injective.eq_iff]
  have ho : Omit S u f ↔ Omit S (σ u) (E f) := by
    unfold Omit
    simp only [ne_eq,h]
  by_cases hu : Omit S u f
  · have hc : Concord G H S f (E f) :=
      fun i hi j hj => hk _ (mem_univ _) (hu i hi) _ (mem_univ _) (hu j hj)
    rw [hp _ _ hc,ho]
  rw [← ho]
  simp [hu]

private def Sees (P : (V ≃ V) → Prop) (S : Finset V) (l u : V) :=
  ∀ f, P f → ∀ i ∈ S, f i = u → f l = u

private def pointed (P : (V ≃ V) → Prop) (l u : V) := fun f => P f ∧ f l = u

private lemma split_tally {P : (V ≃ V) → Prop} (hl : l ∈ S) (h : Sees P S l u) :
    tally P = tally (pointed P l u) + tally (fun f => P f ∧ Omit S u f) := by
  unfold tally
  rw [← sum_add_distrib]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases hp : P f
  · have he : Omit S u f ↔ f l ≠ u := ⟨fun ho => ho _ hl,fun hn i hi h' => hn (h f hp i hi h')⟩
    by_cases h' : f l = u <;> simp [pointed,hp,he,h']
  simp [pointed,hp]

private lemma MatchDeck.point (hd : MatchDeck G H σ) (hs : S ≠ univ) (hl : l ∈ S)
    {P Q : (V ≃ V) → Prop} (hp : ∀ f g, Concord G H S f g → (P f ↔ Q g))
    (hg : Sees P S l u) (hh : Sees Q S l (σ u)) :
    tally (pointed P l u) = tally (pointed Q l (σ u)) := by
  have e := hd.raw hs hp
  rw [split_tally hl hg,split_tally hl hh,hd.avoiding S u hp] at e
  exact Nat.add_right_cancel e

/-- A part whose only possible low-degree vertex is the marked one. -/
private def Sound (G : SimpleGraph V) (S : Finset V) (l : V) :=
  l ∈ S ∧ ∀ i ∈ S, i ≠ l → 2 ≤ (nbr G S i).card

private def CopyPart (G : SimpleGraph V) (S : Finset V) (H : SimpleGraph V) (f : V ≃ V) :=
  ∀ i ∈ S, ∀ j ∈ S, G.Adj i j ↔ H.Adj (f i) (f j)

private lemma CopyPart.detect (hs : Sound G S l) (hu : (H.neighborSet u).ncard = 1) :
    Sees (CopyPart G S H) S l u := by
  intro f hf i hi he
  by_cases h : i = l
  · rwa [← h]
  have hle : (nbr G S i).image f ⊆ nbr H univ u := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨hv,ha⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,he ▸ (hf _ hi _ hv).mp ha⟩
  have hc := card_le_card hle
  rw [card_image_of_injective _ f.injective,nbr_all,hu] at hc
  have := hs.2 _ hi h
  omega

omit [Fintype V] in
private lemma copy_iff (K : SimpleGraph V) {f g : V ≃ V} (he : Concord G H S f g) :
    CopyPart K S G f ↔ CopyPart K S H g := by
  exact ⟨fun h i hi j hj => (h i hi j hj).trans (he i hi j hj),
    fun h i hi j hj => (h i hi j hj).trans (he i hi j hj).symm⟩

private lemma MatchDeck.marked (hd : MatchDeck G H σ) {K : SimpleGraph V} (hs : S ≠ univ)
    (hl : Sound K S l) (hu : (G.neighborSet u).ncard = 1) :
    tally (pointed (CopyPart K S G) l u) = tally (pointed (CopyPart K S H) l (σ u)) :=
  hd.point hs hl.1 (fun _ _ => copy_iff _) (CopyPart.detect hl hu)
    (CopyPart.detect hl ((hd.1 _).symm.trans hu))

end

/-! ## A covering identity for two pinned parts -/

section

open Finset
variable {V : Type} [Fintype V] {G H K : SimpleGraph V} {σ : V ≃ V}
  {A B S : Finset V} {u l : V}

private lemma convolution (P Q : (V ≃ V) → Prop) :
    ∑ e : V ≃ V, tally (fun f => P f ∧ Q (e.trans f)) = tally P * tally Q := by
  unfold tally
  rw [sum_comm,sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hp : P f
  · simp only [hp,true_and,if_true,one_mul]
    let E : (V ≃ V) ≃ (V ≃ V) :=
      ⟨fun e => e.trans f, fun e => e.trans f.symm, by intro e; ext; simp, by intro e; ext; simp⟩
    exact Fintype.sum_equiv E _ _ fun _ => rfl
  simp [hp]

private def Duo (K : SimpleGraph V) (A B : Finset V) (l : V) (G : SimpleGraph V) (u : V)
    (e : V ≃ V) := fun f => pointed (CopyPart K A G) l u f ∧
      pointed (CopyPart K B G) l u (e.trans f)

omit [Fintype V] in
private lemma duo_fixed {e f : V ≃ V} (h : Duo K A B l G u e f) : e l = l :=
  f.injective (h.2.2.trans h.1.2.symm)

private lemma duo_zero {e : V ≃ V} (h : e l ≠ l) : tally (Duo K A B l G u e) = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  exact if_neg (fun h' => h (duo_fixed h'))

private def see_both (K : SimpleGraph V) (A B : Finset V) (G : SimpleGraph V) (e : V ≃ V) :=
  fun f => CopyPart K A G f ∧ CopyPart K B G (e.trans f)

omit [Fintype V] in
private lemma see_both_eq {e : V ≃ V} (he : e l = l) :
    Duo K A B l G u e = pointed (see_both K A B G e) l u := by
  funext f
  apply propext
  simp only [Duo,pointed,see_both,Equiv.trans_apply,he]
  tauto

private lemma sound_both (ha : Sound K A l) (hb : Sound K B l) (hu : (G.neighborSet u).ncard = 1)
    {e : V ≃ V} (he : e l = l) :
    Sees (see_both K A B G e) (A ∪ B.image e) l u := by
  rintro f ⟨h₁,h₂⟩ i hi h
  rcases Finset.mem_union.mp hi with hi|hi
  · exact CopyPart.detect ha hu f h₁ i hi h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hw := CopyPart.detect hb hu (e.trans f) h₂ _ hj h
  simpa [he] using hw

private lemma MatchDeck.duo (hd : MatchDeck G H σ) (hu : (G.neighborSet u).ncard = 1)
    (ha : Sound K A l) (hb : Sound K B l) {e : V ≃ V} (hs : A ∪ B.image e ≠ univ) :
    tally (Duo K A B l G u e) = tally (Duo K A B l H (σ u) e) := by
  by_cases he : e l = l
  swap
  · rw [duo_zero he,duo_zero he]
  rw [see_both_eq he,see_both_eq he]
  refine hd.point hs (mem_union_left _ ha.1) ?_ (sound_both ha hb hu he)
    (sound_both ha hb ((hd.1 _).symm.trans hu) he)
  intro f g hc
  have h₁ : Concord G H A f g := hc.sub Finset.subset_union_left
  have h₂ : Concord G H B (e.trans f) (e.trans g) := fun i hi j hj =>
    hc _ (mem_union_right _ (mem_image_of_mem _ hi)) _ (mem_union_right _ (mem_image_of_mem _ hj))
  exact and_congr (copy_iff K h₁) (copy_iff K h₂)

private lemma duo_id (G : SimpleGraph V) (u : V) (A B : Finset V) :
    0 < tally (Duo G A B u G u (Equiv.refl V)) := by
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl V,mem_univ _,?_⟩
  rw [if_pos]
  · exact Nat.zero_lt_one
  · exact ⟨⟨fun _ _ _ _ => Iff.rfl,rfl⟩,⟨fun _ _ _ _ => Iff.rfl,rfl⟩⟩

/-- An anchored two-part cover. We count placements by permutations so that
the overlap is encoded by one relative permutation. All terms with a proper
union agree, leaving a positive sum over the spanning placements. -/
private lemma MatchDeck.span (hd : MatchDeck G H σ) (hu : (G.neighborSet u).ncard = 1)
    (ha : Sound G A u) (hb : Sound G B u) (ha' : A ≠ univ) (hb' : B ≠ univ)
    (hab : A ∪ B = univ) :
    ∃ e f : V ≃ V, A ∪ B.image e = univ ∧ Duo G A B u H (σ u) e f := by
  let F := fun e => tally (Duo G A B u G u e)
  let L := fun e => tally (Duo G A B u H (σ u) e)
  have eq : ∑ e, F e = ∑ e, L e := by
    unfold F L Duo
    rw [convolution,convolution,hd.marked ha' ha hu,hd.marked hb' hb hu]
  by_contra! hn
  have zero (e : V ≃ V) (he : A ∪ B.image e = univ) : L e = 0 :=
    Finset.sum_eq_zero (fun f _ => if_neg (hn e f he))
  apply eq.symm.not_lt
  apply Finset.sum_lt_sum
  · intro e _
    by_cases he : A ∪ B.image e = univ
    · rw [zero e he]; exact Nat.zero_le _
    exact (hd.duo hu ha hb he).ge
  refine ⟨Equiv.refl V,mem_univ _,?_⟩
  rw [zero _ (by simpa using hab)]
  exact duo_id _ _ _ _

end

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ : V ≃ V}
  {A B : Finset V} {u x : V}

private lemma MatchDeck.iso_of_edges (h : MatchDeck G H σ) (f : V ≃ V)
    (ha : ∀ i j, G.Adj i j → H.Adj (f i) (f j)) : Nonempty (G ≃g H) := by
  have hs (i) : f '' G.neighborSet i ⊆ H.neighborSet (f i) := by
    rintro _ ⟨j,hj,rfl⟩
    exact ha _ _ hj
  have hl (i) : (G.neighborSet i).ncard ≤ (H.neighborSet (f i)).ncard := by
    rw [← Set.ncard_image_of_injective (G.neighborSet i) f.injective]
    exact Set.ncard_le_ncard (hs i) (Set.toFinite _)
  have he : ∑ i, (G.neighborSet i).ncard = ∑ i, (H.neighborSet (f i)).ncard := by
    simp only [h.1]
    exact (σ.sum_comp (fun i => (H.neighborSet i).ncard)).trans
      (f.sum_comp (fun i => (H.neighborSet i).ncard)).symm
  refine ⟨⟨f,fun {i j} => ⟨fun hij => ?_,ha i j⟩⟩⟩
  have hle : (H.neighborSet (f i)).ncard ≤ (G.neighborSet i).ncard := by
    by_contra! hn
    exact he.not_lt (sum_lt_sum (fun k _ => hl k) ⟨i,mem_univ _,hn⟩)
  have eq : f '' G.neighborSet i = H.neighborSet (f i) :=
    Set.eq_of_subset_of_ncard_le (hs i) (by rwa [Set.ncard_image_of_injective _ f.injective])
  have hw : f j ∈ f '' G.neighborSet i := eq.symm ▸ (show f j ∈ H.neighborSet (f i) from hij)
  obtain ⟨w,hw,hj⟩ := hw
  exact f.injective hj ▸ (show G.Adj i w from hw)

private def Covers (G : SimpleGraph V) (A B : Finset V) :=
  ∀ i j, G.Adj i j → (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B)

private lemma MatchDeck.glue (hd : MatchDeck G H σ) (he : Covers G A B)
    {e f : V ≃ V} (hc : A ∪ B.image e = univ)
    (hf : CopyPart G A H f) (hg : CopyPart G B H (e.trans f))
    (hfix : ∀ i ∈ A, i ∈ B → e i = i) : Nonempty (G ≃g H) := by
  have hb : B ⊆ B.image e := by
    intro i hi
    by_cases h : i ∈ A
    · exact mem_image.mpr ⟨i,hi,hfix _ h hi⟩
    have hx : i ∈ A ∪ B.image e := hc.symm ▸ mem_univ _
    exact (mem_union.mp hx).resolve_left h
  have hbe := Finset.eq_of_subset_of_card_le hb (card_image_le)
  let t := fun i => if i ∈ B then e i else i
  have ht (i) (hi : i ∈ B) : t i = e i := if_pos hi
  have hn (i) (hi : i ∉ B) : t i = i := if_neg hi
  have h₁ (i) (hi : i ∈ A) : t i = i := by
    by_cases h : i ∈ B
    · rw [ht _ h,hfix _ hi h]
    exact hn _ h
  have h₂ (i) : t i ∈ B ↔ i ∈ B := by
    by_cases h : i ∈ B
    · rw [ht _ h]
      exact ⟨fun _ => h,fun _ => hbe.symm ▸ mem_image_of_mem e h⟩
    rw [hn _ h]
  have hinj : Function.Injective t := by
    intro i j hij
    have heq : i ∈ B ↔ j ∈ B := by rw [← h₂,← h₂ j,hij]
    by_cases hi : i ∈ B
    · rw [ht _ hi,ht _ (heq.mp hi)] at hij
      exact e.injective hij
    rwa [hn _ hi,hn _ (mt heq.mpr hi)] at hij
  let s := Equiv.ofBijective t (Finite.injective_iff_bijective.mp hinj)
  apply hd.iso_of_edges (s.trans f)
  intro i j hij
  change H.Adj (f (t i)) (f (t j))
  rcases he _ _ hij with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [h₁ i hi,h₁ j hj]
    exact (hf _ hi _ hj).mp hij
  rw [ht i hi,ht j hj]
  exact (hg _ hi _ hj).mp hij

private lemma MatchDeck.cut (hd : MatchDeck G H σ) (hu : (G.neighborSet u).ncard = 1)
    (hx : G.Adj u x) (ha : Sound G A u) (hb : Sound G B u)
    (ha' : A ≠ univ) (hb' : B ≠ univ) (hab : A ∪ B = univ)
    (hk : A ∩ B = {u,x}) (he : Covers G A B) : Nonempty (G ≃g H) := by
  obtain ⟨e,f,hc,hh⟩ := hd.span hu ha hb ha' hb' hab
  have he' := duo_fixed hh
  apply hd.glue he hc hh.1.1 hh.2.1
  intro i hi hj
  have hmem := mem_inter.mpr ⟨hi,hj⟩
  rw [hk,mem_insert,mem_singleton] at hmem
  rcases hmem with rfl|rfl
  · exact he'
  have h₁ := (hh.1.1 _ ha.1 _ hi).mp hx
  have h₂ := (hh.2.1 _ hb.1 _ hj).mp hx
  simp only [Equiv.trans_apply,he',hh.1.2] at h₁ h₂
  have hdeg : (nbr H univ (σ u)).card = 1 := by rw [nbr_all,← hd.1,hu]
  exact f.injective (Finset.card_le_one_iff.mp hdeg.le (mem_filter.mpr ⟨mem_univ _,h₂⟩)
    (mem_filter.mpr ⟨mem_univ _,h₁⟩))

end

/-! ## Disconnected remainder after removal of a leaf and its support -/

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ : V ≃ V}
  {u x : V}

private def Wing (P : V → Prop) (u x : V) : Finset V :=
  univ.filter fun i => i = u ∨ i = x ∨ P i

private lemma wing_mem {P : V → Prop} {i : V} :
    i ∈ Wing P u x ↔ i = u ∨ i = x ∨ P i := by simp [Wing]

private lemma wing_sound (hg : G.Connected) (hu : (G.neighborSet u).ncard = 1)
    (hx : G.Adj u x) (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (P : V → Prop) (hne : ∃ i, i ≠ u ∧ i ≠ x ∧ P i)
    (hcl : ∀ i j, i ≠ u → i ≠ x → j ≠ u → j ≠ x → G.Adj i j → P i → P j) :
    Sound G (Wing P u x) u := by
  refine ⟨wing_mem.mpr (.inl rfl),?_⟩
  intro i hi hnu
  by_cases he : i = x
  · subst i
    obtain ⟨v,hv⟩ := hne
    obtain ⟨p⟩ := hg.preconnected v x
    obtain ⟨w,⟨hw,hx',hp⟩,y,hy,ha⟩ := PartialTwoTree.walk_crosses_set
      {i | i ≠ u ∧ i ≠ x ∧ P i} p hv (by simp)
    have hyx : y = x := by
      by_contra hyx
      have hyu : y ≠ u := by
        intro he
        subst y
        have ht : (nbr G univ u).card = 1 := by rwa [nbr_all]
        exact hx' (card_le_one_iff.mp ht.le (mem_filter.mpr ⟨mem_univ _,ha.symm⟩)
          (mem_filter.mpr ⟨mem_univ _,hx⟩))
      exact hy ⟨hyu,hyx,hcl w y hw hx' hyu hyx ha hp⟩
    subst y
    have hs : ({u,w} : Finset V) ⊆ nbr G (Wing P u x) x := by
      intro z hz
      rw [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨wing_mem.mpr (.inl rfl),hx.symm⟩
      exact mem_filter.mpr ⟨wing_mem.mpr (.inr (.inr hp)),ha.symm⟩
    simpa [hw.symm] using card_le_card hs
  have hp := ((wing_mem.mp hi).resolve_left hnu).resolve_left he
  have hs : nbr G univ i ⊆ nbr G (Wing P u x) i := by
    intro j hj
    obtain ⟨_,ha⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨wing_mem.mpr ?_,ha⟩
    by_cases h : j = u
    · exact .inl h
    by_cases h' : j = x
    · exact .inr (.inl h')
    exact .inr (.inr (hcl i j hnu he h h' ha hp))
  have h₁ := card_le_card hs
  rw [nbr_all] at h₁
  exact (hmin i hnu).trans h₁

private lemma MatchDeck.split (hd : MatchDeck G H σ) (hg : G.Connected)
    (hu : (G.neighborSet u).ncard = 1)
    (hx : G.Adj u x) (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (P : V → Prop) (h₁ : ∃ i, i ≠ u ∧ i ≠ x ∧ P i)
    (h₂ : ∃ i, i ≠ u ∧ i ≠ x ∧ ¬ P i)
    (hcl : ∀ i j, i ≠ u → i ≠ x → j ≠ u → j ≠ x → G.Adj i j → (P i ↔ P j)) :
    Nonempty (G ≃g H) := by
  have ha := wing_sound hg hu hx hmin P h₁
    (fun i j hu hx hv hy h => (hcl i j hu hx hv hy h).mp)
  have hb := wing_sound hg hu hx hmin (fun i => ¬ P i) h₂
    (fun i j hu hx hv hy h => mt (hcl i j hu hx hv hy h).mpr)
  obtain ⟨i,hi,hi',hp⟩ := h₁
  obtain ⟨j,hj,hj',hn⟩ := h₂
  apply hd.cut hu hx ha hb
  · intro he
    have hw := wing_mem.mp (show j ∈ Wing P u x by rw [he]; simp)
    tauto
  · intro he
    have hw := wing_mem.mp (show i ∈ Wing (fun i => ¬ P i) u x by rw [he]; simp)
    tauto
  · ext
    simp only [mem_union,wing_mem,mem_univ]
    tauto
  · ext
    simp only [mem_inter,wing_mem,mem_insert,mem_singleton]
    tauto
  intro v w hvw
  simp only [wing_mem]
  by_cases h : v = u ∨ v = x ∨ w = u ∨ w = x
  · tauto
  push Not at h
  rw [hcl v w h.1 h.2.1 h.2.2.1 h.2.2.2 hvw]
  tauto

private lemma MatchDeck.support_cut (hd : MatchDeck G H σ) (hn : 3 ≤ Fintype.card V)
    (hg : G.Connected) (hu : (G.neighborSet u).ncard = 1)
    (hx : G.Adj u x) (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (hcut : ¬ (G.induce {i | i ≠ u ∧ i ≠ x}).Connected) :
    Nonempty (G ≃g H) := by
  let S := {i | i ≠ u ∧ i ≠ x}
  let K := G.induce S
  have hs : Nonempty S := by
    by_contra hh
    have hsub : (univ : Finset V) ⊆ {u,x} := by
      intro i _
      by_cases hi : i = u
      · exact mem_insert.mpr (.inl hi)
      by_cases hj : i = x
      · exact mem_insert.mpr (.inr (mem_singleton.mpr hj))
      exact (hh ⟨⟨i,hi,hj⟩⟩).elim
    have := card_le_card hsub
    rw [card_univ,card_pair hx.ne] at this
    omega
  have hp : ¬ K.Preconnected := fun h => hcut ⟨h⟩
  change ¬ (∀ a b, K.Reachable a b) at hp
  push Not at hp
  obtain ⟨a,b,hab⟩ := hp
  let P := fun i => ∃ j : S, j.val = i ∧ K.Reachable a j
  refine hd.split hg hu hx hmin P ⟨a,a.property.1,a.property.2,a,rfl,.rfl⟩
    ⟨b,b.property.1,b.property.2,?_⟩ ?_
  · rintro ⟨j,hj,h⟩
    exact hab (Subtype.ext hj ▸ h)
  intro i j hi hi' hj hj' h
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact ⟨⟨j,hj,hj'⟩,rfl,ht.trans (SimpleGraph.Adj.reachable (G := K) h)⟩
  · rintro ⟨t,rfl,ht⟩
    exact ⟨⟨i,hi,hi'⟩,rfl,ht.trans (SimpleGraph.Adj.reachable (G := K) h.symm)⟩

end

/-! ## Choosing a common leaf card -/

section

open Finset
variable {V : Type} {G H K : SimpleGraph V} {x y u v : V} {S U : Finset V} {f σ : V ≃ V}

private def LeafAt (G : SimpleGraph V) (u x : V) := ∀ j, G.Adj u j ↔ j = x

private lemma LeafAt.edge (h : LeafAt G u x) : G.Adj u x := (h _).mpr rfl
private lemma LeafAt.ne (h : LeafAt G u x) : u ≠ x := h.edge.ne

private lemma LeafAt.deg (h : LeafAt G u x) : (G.neighborSet u).ncard = 1 :=
  Set.ncard_eq_one.mpr ⟨x,by ext j; exact h j⟩

private lemma exists_parent (h : (G.neighborSet u).ncard = 1) : ∃ x, LeafAt G u x := by
  obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp h
  exact ⟨x,fun j => Set.ext_iff.mp hx j⟩

private lemma Moves.degree (h : Moves G S H U f) (hx : x ∈ S) :
    (nbr G S x).card = (nbr H U (f x)).card := by
  have he : (nbr G S x).image f = nbr H U (f x) := by
    ext i
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w,hw,e⟩
      have h' := f.injective e
      subst w
      obtain ⟨hj,ha⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(h.mem _).mp hj,(h.adj x hx j hj).mp ha⟩
    intro hj
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    have h' := (h.mem _).mpr hj
    exact ⟨j,mem_filter.mpr ⟨h',(h.adj _ hx _ h').mpr ha⟩,rfl⟩
  rw [← he,card_image_of_injective _ f.injective]

private lemma Moves.thenMove (h : Moves G S H U f) {D : Finset V} (h' : Moves H U K D σ) :
    Moves G S K D (f.trans σ) := by
  refine ⟨fun i => (h.mem i).trans (h'.mem _),?_⟩
  exact fun i hi j hj => (h.adj i hi j hj).trans
    (h'.adj _ ((h.mem i).mp hi) _ ((h.mem j).mp hj))

variable [Fintype V]

private lemma MatchDeck.normalize (h : MatchDeck G H σ) (u : V) :
    ∃ K : SimpleGraph V, ∃ τ, Nonempty (K ≃g H) ∧ MatchDeck G K τ ∧ τ u = u ∧
      Agree G K univ u := by
  obtain ⟨f,hf,ha⟩ := h.2 u
  let K := H.comap f
  let e : K ≃g H := ⟨f,fun {_ _} => Iff.rfl⟩
  refine ⟨K,σ.trans f.symm,⟨e⟩,⟨?_,?_⟩,f.symm_apply_eq.mpr hf.symm,ha⟩
  · intro i
    have he := PartialTwoTree.theory_card_ncard_iso e (f.symm (σ i))
    change (H.neighborSet (f (f.symm (σ i)))).ncard = _ at he
    rw [f.apply_symm_apply] at he
    exact (h.1 i).trans he
  intro v
  obtain ⟨g,hg,hk⟩ := h.2 v
  refine ⟨g.trans f.symm,congrArg f.symm hg,?_⟩
  intro i hi he j hj he'
  change G.Adj i j ↔ H.Adj (f (f.symm (g i))) (f (f.symm (g j)))
  rw [f.apply_symm_apply,f.apply_symm_apply]
  exact hk i hi he j hj he'

private lemma Agree.base (ha : Agree G H univ u) :
    Moves G (univ.erase u) H (univ.erase u) (Equiv.refl V) :=
  ⟨fun _ => Iff.rfl,fun _ hi _ hj => ha _ (mem_univ _) (mem_erase.mp hi).1
    _ (mem_univ _) (mem_erase.mp hj).1⟩

private lemma Agree.same_leaf (h : Agree G H univ u) (hg : LeafAt G u x) (hh : LeafAt H u x) :
    G = H := by
  ext i j
  by_cases hi : i = u
  · rw [hi,hg,hh]
  by_cases hj : j = u
  · rw [hj,G.adj_comm,H.adj_comm,hg,hh]
  exact h _ (mem_univ _) hi _ (mem_univ _) hj

private lemma degree_out (G : SimpleGraph V) (x u : V) :
    (nbr G (univ.erase u) x).card + (if G.Adj x u then 1 else 0) = (G.neighborSet x).ncard := by
  have he : nbr G (univ.erase u) x = (nbr G univ x).erase u := by
    ext
    simp only [nbr,mem_filter,mem_erase]
    tauto
  rw [he,← nbr_all]
  split
  · exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _,by assumption⟩)
  rw [erase_eq_of_notMem (by simp [nbr, *]),Nat.add_zero]

private lemma degree_stripped (h : LeafAt G u x) (i : V) :
    (nbr G (univ.erase u) i).card + (if i = x then 1 else 0) = (G.neighborSet i).ncard := by
  have hd := degree_out G i u
  rw [G.adj_comm,h i] at hd
  exact hd

private lemma parent_degree (ha : Agree G H univ u) (hx : LeafAt G u x) (hy : LeafAt H u y)
    (h : MatchDeck G H σ) :
    (nbr G (univ.erase u) x).card = (nbr G (univ.erase u) y).card := by
  let d := fun i => (nbr G (univ.erase u) i).card
  have dh (i : V) : d i = (nbr H (univ.erase u) i).card := by
    by_cases hi : i = u
    · subst i
      have hx' := degree_stripped hx u
      have hy' := degree_stripped hy u
      rw [if_neg hx.ne,hx.deg] at hx'
      rw [if_neg hy.ne,hy.deg] at hy'
      exact hx'.trans hy'.symm
    exact ha.base.degree (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have hs (a : V) (K : SimpleGraph V) (he : LeafAt K u a)
      (hd : ∀ i, d i = (nbr K (univ.erase u) i).card) :
      ∑ i, (K.neighborSet i).ncard ^ 2 = (∑ i, d i ^ 2) + (2 * d a + 1) := by
    have hw (i : V) : (K.neighborSet i).ncard ^ 2 =
        d i ^ 2 + if i = a then 2 * d a + 1 else 0 := by
      rw [← degree_stripped he i,← hd]
      by_cases hi : i = a
      · rw [hi,if_pos rfl,if_pos rfl]
        ring
      rw [if_neg hi,if_neg hi]
      simp
    rw [sum_congr rfl (fun i _ => hw i), sum_add_distrib]
    simp
  have he := hs x G hx (fun _ => rfl)
  simp only [h.1] at he
  rw [σ.sum_comp (fun i => (H.neighborSet i).ncard ^ 2),hs y H hy dh] at he
  change d x = d y
  omega

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {C S : Finset V}
  {x y u : V} {f σ : V ≃ V} {a b : T}

private lemma Moves.erase (h : Moves G C H S f) (he : f x = y) :
    Moves G (C.erase x) H (S.erase y) f := by
  refine ⟨?_,fun _ hi _ hj => h.adj _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2⟩
  intro i
  simp only [mem_erase,← he,f.injective.ne_iff,h.mem]

private lemma Fits.subtree (h : (G.induce (↑S : Set V)).IsTree) (hx : x ∈ S) :
    ∃ a, Fits G S x a := by
  obtain ⟨a,p⟩ := fits_tree h (⟨x,hx⟩ : (↑S : Set V))
  have q := p.image G Subtype.val (fun _ _ _ _ he => Subtype.val_injective he)
    (fun _ _ _ _ => Iff.rfl)
  have he : (Finset.univ : Finset (↑S : Set V)).image Subtype.val = S := by
    ext i
    rw [mem_image]
    exact ⟨fun ⟨j,_,e⟩ => e ▸ (show j.val ∈ S from j.property),fun hi => ⟨⟨i,hi⟩,mem_univ _,rfl⟩⟩
  rw [he] at q
  exact ⟨_,q⟩

variable [Fintype V]

private lemma min_of_thick (h : Thick G (univ.erase u)) (i) (hi : i ≠ u) :
    2 ≤ (G.neighborSet i).ncard := by
  have := h _ (mem_erase.mpr ⟨hi,mem_univ i⟩)
  have h' := degree_out G i u
  omega

private lemma agreement_parent (h : MatchDeck G H σ) (he : Agree G H univ u)
    (hx : LeafAt G u x) (hy : LeafAt H u y)
    (ht : Thick G (univ.erase u)) :
    σ x = y ∧ ∃ f : V ≃ V, f x = y ∧ f u = u ∧
      Moves G ((univ.erase u).erase x) G ((univ.erase u).erase y) f := by
  have hth : Thick H (univ.erase u) := by
    intro i hi
    exact (ht i hi).trans (le_of_eq (he.base.degree hi))
  obtain ⟨f,hf,ha⟩ := h.2 x
  have hs : H.neighborSet (f u) ⊆ {f x} := by
    intro w hw
    obtain ⟨j,rfl⟩ := f.surjective w
    by_cases hj : j = x
    · exact congrArg f hj
    exact (hj ((hx j).mp ((ha _ (mem_univ _) hx.ne _ (mem_univ _) hj).mpr hw))).elim
  have hf' : f u = u := by
    by_contra hn
    have hle := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    have := min_of_thick hth (f u) hn
    omega
  have hfy : f x = y := by
    have ha : y ∈ H.neighborSet (f u) := by rw [hf']; exact hy.edge
    exact (show y = f x from hs ha).symm
  refine ⟨hf.symm.trans hfy,f,hfy,hf',?_,?_⟩
  · intro i
    simp only [mem_erase,mem_univ,← hfy,and_true,ne_eq,f.injective.eq_iff]
    have h₁ : f i = u ↔ i = u := ⟨fun e => f.injective (e.trans hf'.symm),fun e => (congrArg f e).trans hf'⟩
    rw [h₁]
  · intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_erase.mp hi
    obtain ⟨hj,hj'⟩ := mem_erase.mp hj
    exact (ha _ (mem_univ _) hi _ (mem_univ _) hj).trans
      (he _ (mem_univ _) (fun h => (mem_erase.mp hi').1 (f.injective (h.trans hf'.symm)))
        _ (mem_univ _) (fun h => (mem_erase.mp hj').1 (f.injective (h.trans hf'.symm)))).symm

private lemma Agree.iso (he : Agree G H univ u) (hx : LeafAt G u x) (hy : LeafAt H u y)
    (hf : f u = u) (hf' : f x = y) (hm : Moves G (univ.erase u) G (univ.erase u) f) :
    Nonempty (G ≃g H) := by
  have h₁ (j : V) : G.Adj u j ↔ H.Adj (f u) (f j) := by
    rw [hf,hx j,hy (f j),← hf',f.injective.eq_iff]
  refine ⟨⟨f,?_⟩⟩
  intro i j
  by_cases hi : i = u
  · subst i
    exact (h₁ j).symm
  by_cases hj : j = u
  · subst j
    rw [H.adj_comm,G.adj_comm]
    exact (h₁ i).symm
  exact ((hm.thenMove he.base).adj _ (mem_erase.mpr ⟨hi,mem_univ _⟩)
    _ (mem_erase.mpr ⟨hj,mem_univ _⟩)).symm

end

/-! ## The support-deleted remainder when it is a tree -/

section

open Finset
variable {V : Type} {G H : SimpleGraph V} {S C A B : Finset V}
  {x y u : V} {f : V ≃ V} {a b : T}

private def rod : ℕ → T
 | 0 => tip
 | 1 => tip
 | n + 2 => up (rod (n+1))

private def Thin (G : SimpleGraph V) (S : Finset V) (x : V) :=
  ∀ i ∈ S, i ≠ x → (nbr G S i).card ≤ 2

private lemma Thin.branch (h : Thin G (A ∪ B) x) (p : Fits G A x a) (q : Fits G B y b)
    (k : Link G A B x y) : Thin G B y ∧ (nbr G B y).card ≤ 1 := by
  have hn (i) (hi : i ∈ B) : (nbr G B i).card + (if i = y then 1 else 0) ≤ 2 := by
    have hne : i ≠ x := fun he => Finset.disjoint_left.mp k.sep p.mem (he ▸ hi)
    have hh := h i (mem_union_right _ hi) hne
    rwa [Finset.union_comm,k.flip.deg p.mem hi] at hh
  exact ⟨fun i hi _ => by have := hn i hi; omega, by simpa using hn y q.mem⟩

private lemma Fits.rod_eq (p : Fits G S x a) (h : Thin G S x)
    (h₁ : (nbr G S x).card ≤ 1) : rod (mass a) = a := by
  induction p with
  | one => rw [mass_tip]; rfl
  | @join A B x y a b p q k _ ih =>
    rw [k.deg q.mem p.mem,if_pos rfl] at h₁
    have ha := p.root_zero.mp (by omega)
    obtain ⟨hb,hb'⟩ := h.branch p q k
    have he := ih hb hb'
    subst a
    change rod (mass (up b)) = up b
    rw [mass_up]
    have hn := mass_pos b
    obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hn'] at he
    rw [hn',rod]
    exact congrArg up he

private lemma Fits.thin_kids (p : Fits G S x a) (h : Thin G S x) :
    (orders a).map rod = kids a := by
  unfold orders
  rw [Multiset.map_map]
  refine (Multiset.map_congr (f := rod ∘ mass) (g := fun z => z) rfl ?_).trans
    (Multiset.map_id' _)
  intro b hb
  obtain ⟨y,A,B,c,rfl,rfl,t,v,k⟩ := p.child hb
  exact v.rod_eq (h.branch t v k).1 (h.branch t v k).2

private lemma Fits.root_iso [Fintype V] (p : Fits G S x a) (q : Fits H S y a) :
    ∃ f : V ≃ V, Moves G S H S f ∧ f x = y ∧ ∀ i ∉ S, f i = i := by
  obtain ⟨t,ht,he⟩ := p.maps q
  let u := fun i => if i ∈ S then t i else i
  have h₁ (i) (hi : i ∈ S) : u i = t i := if_pos hi
  have h₂ (i) (hi : i ∉ S) : u i = i := if_neg hi
  have h₃ (i) : i ∈ S ↔ u i ∈ S := by
    by_cases hi : i ∈ S
    · rw [h₁ _ hi]
      exact ⟨fun _ => ht.mem _ hi,fun _ => hi⟩
    rw [h₂ _ hi]
  have hinj : Function.Injective u := by
    intro i j hij
    have h₄ : i ∈ S ↔ j ∈ S := by rw [h₃ i,h₃ j,hij]
    by_cases hi : i ∈ S
    · rw [h₁ _ hi,h₁ _ (h₄.mp hi)] at hij
      exact ht.inj _ hi _ (h₄.mp hi) hij
    rwa [h₂ _ hi,h₂ _ (mt h₄.mpr hi)] at hij
  refine ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hinj),
    ⟨h₃,?_⟩,(h₁ _ p.mem).trans he,h₂⟩
  intro i hi j hj
  change G.Adj i j ↔ H.Adj (u i) (u j)
  rw [h₁ _ hi,h₁ _ hj]
  exact (ht.adj _ hi _ hj).symm

private lemma degree_erase (G : SimpleGraph V) (S : Finset V) (x i : V) (hx : x ∈ S) :
    (nbr G (S.erase x) i).card + (if G.Adj i x then 1 else 0) = (nbr G S i).card := by
  have he : nbr G (S.erase x) i = (nbr G S i).erase x := by
    ext j
    simp only [nbr,mem_filter,mem_erase]
    tauto
  rw [he]
  split
  · exact card_erase_add_one (mem_filter.mpr ⟨hx,by assumption⟩)
  rw [erase_eq_of_notMem (by simp [nbr, *]),Nat.add_zero]

private lemma Moves.fill (h : Moves G (C.erase x) G (C.erase y) f) (hx : x ∈ C) (hy : y ∈ C)
    (he : f x = y) (hm : ∀ i, i ∈ C ↔ f i ∈ C)
    (hd : ∀ i ∈ C.erase x, (nbr G C i).card = (nbr G C (f i)).card) :
    Moves G C G C f := by
  have hi (i : V) (h₀ : i ∈ C) : G.Adj i x ↔ G.Adj (f i) (f x) := by
    by_cases hix : i = x
    · simp [hix]
    rw [he]
    have h₁ := degree_erase G C _ i hx
    have h₂ := degree_erase G C _ (f i) hy
    have hm' : i ∈ C.erase x := mem_erase.mpr ⟨hix,h₀⟩
    rw [h.degree hm',hd _ hm'] at h₁
    split_ifs at h₁ h₂ <;> first | omega | tauto
  refine ⟨hm,?_⟩
  intro i h₁ j h₂
  by_cases hix : i = x
  · subst i
    rw [G.adj_comm x j,G.adj_comm (f x) (f j)]
    exact hi _ h₂
  by_cases hjx : j = x
  · subst j
    exact hi _ h₁
  exact h.adj _ (mem_erase.mpr ⟨hix,h₁⟩) _ (mem_erase.mpr ⟨hjx,h₂⟩)

private lemma erase_sum (G : SimpleGraph V) (hx : x ∈ C) :
    ∑ i ∈ C.erase x, (nbr G C i).card =
    (∑ i ∈ C.erase x, (nbr G (C.erase x) i).card) + (nbr G C x).card := by
  have h : (C.erase x).filter (fun i => G.Adj i x) = nbr G C x := by
    ext i
    simp only [mem_filter,mem_erase,nbr,G.adj_comm i x]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne',h.1⟩,h.2⟩⟩
  have he := Finset.sum_congr (s₁ := C.erase x) rfl (fun i _ => degree_erase G C x i hx)
  rw [← he,sum_add_distrib,← Finset.sum_filter,h]
  simp

private lemma two_remainder (g : Thick G C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y)
    (hdeg : (nbr G C x).card = (nbr G C y).card) (p : Fits G (C.erase x) y a) :
    ∀ i ∈ C, i ≠ x → i ≠ y → (nbr G C i).card = 2 := by
  let R := (C.erase x).erase y
  have hm : y ∈ C.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
  have hs : ∑ i ∈ R, (2 : ℕ) = ∑ i ∈ R, (nbr G C i).card := by
    have h₁ := p.sum_degree
    have h₂ := erase_sum G hx
    have h₃ := Finset.add_sum_erase (C.erase x) (fun i => (nbr G C i).card) hm
    have h₄ := card_erase_add_one hm
    dsimp [R]
    rw [sum_const,smul_eq_mul]
    omega
  intro i hi h₁ h₂
  apply le_antisymm _ (g i hi)
  by_contra! hh
  exact hs.not_lt (Finset.sum_lt_sum (fun j hj => g _ (mem_erase.mp (mem_erase.mp hj).2).2)
    ⟨i,mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hi⟩⟩,hh⟩)

private lemma thin_erase (G : SimpleGraph V) (C : Finset V) (x y : V)
    (h : ∀ i ∈ C, i ≠ x → i ≠ y → (nbr G C i).card = 2) : Thin G (C.erase x) y := by
  intro i hi hn
  obtain ⟨hi',hi⟩ := mem_erase.mp hi
  exact (card_le_card (nbr_le _ _ (erase_subset _ _))).trans (h _ hi hi' hn).le

private lemma swap_move (G : SimpleGraph V) (C : Finset V) (hx : x ∈ C) (hy : y ∈ C) :
    Moves (G.comap (Equiv.swap x y)) (C.erase x) G (C.erase y) (Equiv.swap x y) := by
  have hm : Moves (G.comap (Equiv.swap x y)) C G C (Equiv.swap x y) := by
    refine ⟨fun i => ?_,fun _ _ _ _ => Iff.rfl⟩
    by_cases h : i = x
    · simp [h,hx,hy]
    by_cases h' : i = y
    · simp [h',hx,hy]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  exact hm.erase (Equiv.swap_apply_left _ _)

private lemma spider_swap [Fintype V] (g : Thick G C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y)
    (hdeg : (nbr G C x).card = (nbr G C y).card) (p : Fits G (C.erase x) y a)
    (q : Fits G (C.erase y) x b) :
    ∃ e : V ≃ V, Moves G C G C e ∧ e x = y ∧ ∀ i ∉ C, e i = i := by
  let K := G.comap (Equiv.swap x y)
  have ht := swap_move G C hx hy
  have q' := q.image K (Equiv.swap x y) (fun _ _ _ _ he => (Equiv.swap x y).injective he)
    (by intro i _ j _; simp [K])
  have hS : (C.erase y).image (Equiv.swap x y) = C.erase x := by
    ext i
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (ht.inverse.mem _).mp hj
    intro hi
    exact ⟨_,(ht.mem i).mp hi,by simp⟩
  rw [hS,Equiv.swap_apply_left] at q'
  have hag : Agree G K (C.erase x) y := by
    intro i hi hi' j hj hj'
    change G.Adj i j ↔ G.Adj (Equiv.swap x y i) (Equiv.swap x y j)
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1 hi',
      Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hj).1 hj']
  have he := p.orders_eq q' hag
  have hh := two_remainder g hx hy hne hdeg p
  have hc : a = b := by
    apply kids_inj
    rw [← p.thin_kids (thin_erase _ _ _ _ hh),he]
    exact q.thin_kids (thin_erase _ _ _ _ (fun i hi h₁ h₂ => hh i hi h₂ h₁))
  subst b
  obtain ⟨e,hm,he',he₀⟩ := p.root_iso q'
  let F := e.trans (Equiv.swap x y)
  have hF : F x = y := by simp [F,he₀ x (by simp)]
  have hF' : F y = x := by simp [F,he']
  have ho (i : V) (hi : i ∉ C) : F i = i := by
    change Equiv.swap x y (e i) = i
    rw [he₀ _ (by simp [hi])]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (h.symm ▸ hx)) (fun h => hi (h.symm ▸ hy))
  refine ⟨F,?_,hF,ho⟩
  have hr : ∀ i, i ∈ C ↔ F i ∈ C := by
    intro i
    by_cases hi : i ∈ C
    · have h : F i ∈ C := by
        by_contra hn
        exact hn ((F.injective (ho _ hn)).symm ▸ hi)
      exact iff_of_true hi h
    rw [ho _ hi]
  refine (hm.thenMove ht).fill hx hy hF hr ?_
  intro i hi
  change (nbr G C i).card = (nbr G C (F i)).card
  by_cases hyi : i = y
  · rw [hyi,hF',hdeg]
  obtain ⟨hix,hi⟩ := mem_erase.mp hi
  have h₁ : F i ≠ x := by rw [← hF']; exact F.injective.ne hyi
  have h₂ : F i ≠ y := by rw [← hF]; exact F.injective.ne hix
  rw [hh i hi hix hyi,hh _ ((hr _).mp hi) h₁ h₂]

private lemma Moves.image (h : Moves G A H B f) : A.image f = B := by
  ext i
  rw [mem_image]
  exact ⟨by rintro ⟨w,hw,rfl⟩; exact (h.mem _).mp hw, fun hi =>
    ⟨f.symm i,(h.mem _).mpr (by simpa),f.apply_symm_apply _⟩⟩

private lemma Moves.transport (h : Moves G A H B f) (p : Fits G A x a) : Fits H B (f x) a := by
  have h' := p.image H f (fun _ _ _ _ he => f.injective he)
    (fun i hi j hj => (h.adj i hi j hj).symm)
  rwa [h.image] at h'

private lemma Agree.spider [Fintype V] {σ : V ≃ V} (he : Agree G H univ u)
    (hd : MatchDeck G H σ) (hx : LeafAt G u x) (hy : LeafAt H u y)
    (ht : Thick G (univ.erase u))
    (hs : (G.induce {v | v ≠ u ∧ v ≠ x}).IsTree) : Nonempty (G ≃g H) := by
  by_cases h : x = y
  · subst y
    rw [he.same_leaf hx hy]
    exact ⟨SimpleGraph.Iso.refl⟩
  let C := (univ : Finset V).erase u
  have hc : x ∈ C := mem_erase.mpr ⟨Ne.symm hx.ne,mem_univ _⟩
  have hc' : y ∈ C := mem_erase.mpr ⟨Ne.symm hy.ne,mem_univ _⟩
  have hS : {v | v ≠ u ∧ v ≠ x} = (↑(C.erase x) : Set V) := by
    ext
    simp [C,and_comm]
  rw [hS] at hs
  obtain ⟨_,p⟩ := Fits.subtree hs (mem_erase.mpr ⟨Ne.symm h,hc'⟩)
  obtain ⟨_,f,_,_,hf⟩ := agreement_parent hd he hx hy ht
  obtain ⟨_,q⟩ := (hf.transport p).reroot (mem_erase.mpr ⟨h,hc⟩)
  obtain ⟨e,hm,he',h₀⟩ := spider_swap ht hc hc' h (parent_degree he hx hy hd) p q
  exact he.iso hx hy (h₀ u (by simp)) he' hm

end

/-! ## Comparing the sizes of the attachments in a core orbit -/

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {C D : Finset V}
  {P Q : V → Prop} {r s : V → T} {x y : V} {f : V ≃ V}

private def Site (G : SimpleGraph V) (C : Finset V) (x y : V) :=
  ∃ f : V ≃ V, Moves G C G C f ∧ f x = y

private def Respects (G : SimpleGraph V) (C : Finset V) (H : SimpleGraph V) (D : Finset V)
    (P Q : V → Prop) :=
  ∀ f, Moves G C H D f → ∀ i ∈ C, (P i ↔ Q (f i))

private lemma Respects.rev (h : Respects G C H D P Q) : Respects H D G C Q P := by
  intro f hf i hi
  simpa using (h f.symm hf.inverse (f i) ((hf.mem _).mp hi)).symm

private lemma respects_site (h : Moves G C H D f) (x : V) :
    Respects G C H D (Site G C x) (Site H D (f x)) := by
  intro e he i _
  constructor
  · rintro ⟨t,ht,ht'⟩
    exact ⟨_,(h.inverse.thenMove ht).thenMove he,by simp [ht']⟩
  · rintro ⟨t,ht,ht'⟩
    exact ⟨_,(h.thenMove ht).thenMove he.inverse,by simp [ht']⟩

private def weight (C : Finset V) (P : V → Prop) (r : V → T) :=
  ∑ i ∈ C, if P i then mass (r i) else 0

private lemma Align.weight_eq (h : Align G C r H D s) (hp : Respects G C H D P Q) :
    weight C P r = weight D Q s := by
  obtain ⟨f,hf,he⟩ := h
  exact Finset.sum_equiv f hf.mem (fun i hi => by simp only [hp f hf _ hi,he _ hi])

private lemma weight_update (hx : x ∈ C) (P : V → Prop) {a : T} (ht : Trim (r x) a) :
    weight C P r = weight C P (Function.update r x a) + if P x then 1 else 0 := by
  have h (i : V) : (if P i then mass (r i) else 0) =
      (if P i then mass (Function.update r x a i) else 0) +
        (if i = x then (if P x then 1 else 0) else 0) := by
    by_cases h : i = x
    · subst i
      rw [Function.update_self,ht.order]
      by_cases hp : P x <;> simp [hp]
    rw [Function.update_of_ne h, if_neg h,add_zero]
  unfold weight
  rw [sum_congr rfl (fun i _ => h i),sum_add_distrib]
  simp [hx]

private lemma Lowers.force (h : Lowers G C r H D s) (hp : Respects G C H D P Q)
    (hw : weight D Q s < weight C P r) (hx : x ∈ C) (hn : r x ≠ tip) : P x := by
  by_contra hh
  obtain ⟨a,ha⟩ := exists_trim hn
  obtain ⟨y,hy,b,hb,he⟩ := h _ hx _ ha
  rw [weight_update hx _ ha,weight_update hy _ hb,he.weight_eq hp,if_neg hh] at hw
  omega

private lemma Lowers.weight_le (h : Lowers G C r H D s) (k : Lowers H D s G C r)
    (hp : Respects G C H D P Q) (hm : Many C r) : weight C P r ≤ weight D Q s := by
  by_contra! hw
  obtain ⟨x,hx,y,hy,hxy,hn,hy'⟩ := hm
  have hx' := h.force hp hw hx hn
  have hy'' := h.force hp hw hy hy'
  have hz : weight C (fun i => ¬ P i) r < weight D (fun i => ¬ Q i) s := by
    obtain ⟨a,ha⟩ := exists_trim hn
    obtain ⟨z,ht,b,hb,he⟩ := h _ hx _ ha
    have hn' : ¬ Q z := by
      intro hq
      rw [weight_update hx _ ha,weight_update ht _ hb,he.weight_eq hp,
        if_pos hx',if_pos hq] at hw
      omega
    have hp' : Respects G C H D (fun i => ¬ P i) (fun i => ¬ Q i) :=
      fun f hf i hi => not_congr (hp _ hf i hi)
    rw [weight_update hx _ ha,weight_update ht _ hb,he.weight_eq hp',
      if_neg (not_not.mpr hx'),if_pos hn']
    omega
  obtain ⟨a,ha⟩ := exists_trim hn
  obtain ⟨z,ht,b,hb,f,hf,he⟩ := h _ hx _ ha
  have hn' : ¬ Q z := by
    intro hq
    have h₁ := Align.weight_eq (show Align G C (Function.update r x a) H D
      (Function.update s z b) from ⟨f,hf,he⟩) hp
    rw [weight_update hx _ ha,weight_update ht _ hb,h₁,if_pos hx',if_pos hq] at hw
    omega
  have hfy := (hp _ hf y hy).mp hy''
  have hfz : f y ≠ z := fun e => hn' (e ▸ hfy)
  have hh := he y hy
  rw [Function.update_of_ne hxy.symm,Function.update_of_ne hfz] at hh
  have hp' : Respects H D G C (fun i => ¬ Q i) (fun i => ¬ P i) :=
    fun f hf i hi => not_congr (hp.rev _ hf i hi)
  exact k.force hp' hz ((hf.mem _).mp hy) (hh ▸ hy') hfy

private lemma swap_site (h : Lowers G C r H D s) (k : Lowers H D s G C r)
    (hm : Many C r) (hn : Many D s)
    (hx : x ∈ C) (hy : y ∈ C) (hs : Moves G C H D f)
    (ht : Trim (r x) (r y)) (h₁ : s (f x) = r y) (h₂ : s (f y) = r x)
    (h₃ : ∀ i ∈ C, i ≠ x → i ≠ y → s (f i) = r i) : Site G C x y := by
  have hp := respects_site hs x
  have hw := le_antisymm (h.weight_le k hp hm) (k.weight_le h hp.rev hn)
  have hr : Site G C x x := ⟨Equiv.refl _,⟨fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩,rfl⟩
  have hh : Align G C (Function.update r x (r y)) H D (Function.update s (f y) (r y)) := by
    refine ⟨f,hs,?_⟩
    intro i hi
    by_cases hix : i = x
    · subst i
      rw [Function.update_self]
      by_cases he : f x = f y
      · rw [he,Function.update_self]
      rw [Function.update_of_ne he,h₁]
    by_cases hiy : i = y
    · subst i
      rw [Function.update_of_ne hix,Function.update_self]
    rw [Function.update_of_ne hix,Function.update_of_ne (f.injective.ne hiy),h₃ _ hi hix hiy]
  have ht' : Trim (s (f y)) (r y) := by rwa [h₂]
  rw [weight_update hx _ ht, weight_update ((hs.mem _).mp hy) _ ht',
    hh.weight_eq hp,if_pos hr] at hw
  by_contra he
  rw [if_neg (mt (hp _ hs _ hy).mpr he)] at hw
  omega

end

/-! ## Proper probes containing all vertices outside the core -/

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {S C D A : Finset V} {p q : V → V} {r s : V → T}

private def pull (f : V ≃ V) (C : Finset V) := C.image f.symm

omit [Fintype V] in
private lemma mem_pull {i : V} : i ∈ pull f C ↔ f i ∈ C := by
  unfold pull
  exact ⟨fun h => by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simpa using hj,fun h => mem_image.mpr ⟨_,h,f.symm_apply_apply _⟩⟩

omit [Fintype V] in
private lemma Concord.symm (h : Concord G H S f g) : Concord H G S g f :=
  fun _ hi _ hj => (h _ hi _ hj).symm

private lemma Concord.recognize (h : Concord G H A f g)
    (hx : Crown G univ C p r) (hy : Crown H univ D q s) (he : C.card = D.card)
    (ha : pull f C = A) : pull g D = A := by
  have hm : Moves G C H (A.image g) (f.symm.trans g) := by
    constructor
    · intro i
      have hh : f.symm i ∈ A ↔ i ∈ C := by rw [← ha,mem_pull,f.apply_symm_apply]
      exact ⟨fun hi => mem_image_of_mem _ (hh.mpr hi),fun hi => by
        obtain ⟨j,hj,hj'⟩ := mem_image.mp hi
        exact hh.mp ((g.injective hj') ▸ hj)⟩
    · intro i hi j hj
      have ht (i : V) (hi : i ∈ C) : f.symm i ∈ A := by
        rw [← ha,mem_pull,f.apply_symm_apply]
        exact hi
      simpa using h _ (ht _ hi) _ (ht _ hj)
  have hs := hy.maximal (hm.thick (Finset.Subset.refl _) hx.thick) (subset_univ _)
  have ht : C.image (f.symm.trans g) = D :=
    eq_of_subset_of_card_le hs (by rw [card_image_of_injective _ (f.symm.trans g).injective,he])
  ext i
  rw [mem_pull,← ht,← ha,mem_pull,mem_image]
  exact ⟨fun ⟨j,hj,e⟩ => by
    have e' := g.injective (show g (f.symm j) = g i from e)
    rw [← e',f.apply_symm_apply]
    exact hj,fun hi => ⟨f i,hi,by simp⟩⟩

private def Retains (S C : Finset V) (f : V ≃ V) := S ∪ pull f C = univ

private lemma sum_lost (S C : Finset V) (P : (V ≃ V) → Prop) :
    ∑ A : Finset V, (if S ∪ A = univ then 0 else tally (fun f => P f ∧ pull f C = A)) =
      tally (fun f => P f ∧ ¬ Retains S C f) := by
  have step (A : Finset V) :
      (if S ∪ A = univ then 0 else tally (fun f => P f ∧ pull f C = A)) =
      tally (fun f => (P f ∧ ¬ Retains S C f) ∧ pull f C = A) := by
    split
    · rename_i h
      symm
      apply Finset.sum_eq_zero
      exact fun f _ => if_neg (fun ⟨⟨_,hh⟩,he⟩ => hh (by rwa [Retains,he]))
    rename_i h
    congr 1
    ext f
    exact ⟨fun ⟨hp,he⟩ => ⟨⟨hp,by rwa [Retains,he]⟩,he⟩,fun ⟨hp,he⟩ => ⟨hp.1,he⟩⟩
  rw [sum_congr rfl (fun A _ => step A)]
  unfold tally
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : P f ∧ ¬ Retains S C f
  · simp [h,eq_comm]
  simp [h]

private lemma split_retain (S C : Finset V) (P : (V ≃ V) → Prop) :
    tally P = tally (fun f => P f ∧ Retains S C f) + tally (fun f => P f ∧ ¬ Retains S C f) := by
  unfold tally
  rw [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : Retains S C f <;> simp [h]

/-- In a proper induced pattern one can require the image to contain every
vertex off the core. Count the other placements by the full core preimage. -/
private lemma MatchDeck.retain (hd : MatchDeck G H σ)
    (hx : Crown G univ C p r) (hy : Crown H univ D q s) (he : C.card = D.card)
    (hs : S ≠ univ) {P Q : (V ≃ V) → Prop}
    (hp : ∀ f g, Concord G H S f g → (P f ↔ Q g)) :
    tally (fun f => P f ∧ Retains S C f) = tally (fun f => Q f ∧ Retains S D f) := by
  have eq := hd.raw hs hp
  rw [split_retain S C P,split_retain S D Q,← sum_lost,← sum_lost] at eq
  refine Nat.add_right_cancel (eq.trans (congrArg (_ + ·) ?_))
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : S ∪ A = univ
  · simp only [h,if_true]
  rw [if_neg h,if_neg h]
  symm
  apply hd.raw h
  intro f g hc
  apply and_congr (hp _ _ (hc.sub subset_union_left))
  have hc' := hc.sub (show A ⊆ S ∪ A from subset_union_right)
  exact ⟨hc'.recognize hx hy he,hc'.symm.recognize hy hx he.symm⟩

private lemma MatchDeck.retain_copy (hd : MatchDeck G H σ)
    (hx : Crown G univ C p r) (hy : Crown H univ D q s) (he : C.card = D.card)
    (hs : S ≠ univ) (hc : S ∪ C = univ) :
    ∃ f : V ≃ V, CopyPart G S H f ∧ Retains S D f := by
  have h := hd.retain hx hy he hs (fun _ _ => copy_iff G)
  by_contra! hn
  have hz : tally (fun f => CopyPart G S H f ∧ Retains S D f) = 0 :=
    Finset.sum_eq_zero (fun f _ => if_neg (fun hh => hn f hh.1 hh.2))
  have hp : 0 < tally (fun f => CopyPart G S G f ∧ Retains S C f) := by
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl V,mem_univ _,?_⟩
    rw [if_pos]
    · exact Nat.zero_lt_one
    exact ⟨fun _ _ _ _ => Iff.rfl,by simpa [Retains,pull] using hc⟩
  rw [h,hz] at hp
  omega

end

/-! ## Prescribing the absence of edges to the omitted vertices -/

section

open Finset

variable {V : Type} [Fintype V] {G H K : SimpleGraph V} {σ f g : V ≃ V}
  {S C D A J B : Finset V} {p q : V → V} {r s t : V → T}

private def Touch (G : SimpleGraph V) (B : Finset V) (f : V ≃ V) (k : V) :=
  ∃ i ∈ B, G.Adj (f i) (f k)

private def Halt (G : SimpleGraph V) (B L : Finset V) (P : (V ≃ V) → Prop) :=
  fun f => P f ∧ ∀ j ∈ L, ¬ Touch G B f j

private lemma tally_split (P Q : (V ≃ V) → Prop) :
    tally P = tally (fun f => P f ∧ ¬ Q f) + tally (fun f => P f ∧ Q f) := by
  unfold tally
  rw [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : Q f <;> simp [h]

private lemma halt_split (G : SimpleGraph V) (B L : Finset V) (P : (V ≃ V) → Prop) (i : V) :
    tally (Halt G B L P) = tally (Halt G B (insert i L) P) +
      tally (Halt G B L (fun f => P f ∧ Touch G B f i)) := by
  rw [tally_split _ (fun f => Touch G B f i)]
  unfold Halt
  simp only [Finset.forall_mem_insert,and_assoc,and_left_comm,and_comm]

private def Spare (G : SimpleGraph V) (S B : Finset V) (P : (V ≃ V) → Prop) :=
  ∀ f, P f → ∃ j ∉ S, ¬ Touch G B f j

private lemma MatchDeck.halt (hd : MatchDeck G H σ) (L : Finset V) (hb : B ⊆ S)
    {P Q : (V ≃ V) → Prop} (hp : ∀ f g, Concord G H S f g → (P f ↔ Q g))
    (hg : Spare G S B P) (hh : Spare H S B Q) :
    tally (Halt G B L P) = tally (Halt H B L Q) := by
  induction L using Finset.induction_on generalizing S P Q with
  | empty =>
    unfold Halt
    simp only [notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    by_cases hs : S = univ
    · have hg' (f) : ¬ P f := fun h => by
        obtain ⟨j,hj,_⟩ := hg f h
        exact hj (by simp [hs])
      have hh' (f) : ¬ Q f := fun h => by
        obtain ⟨j,hj,_⟩ := hh f h
        exact hj (by simp [hs])
      simp [tally,hg',hh']
    exact hd.raw hs hp
  | @insert i L _ ih =>
    have e := ih hb hp hg hh
    rw [halt_split _ _ _ _ i,halt_split H _ _ _ i] at e
    refine Nat.add_right_cancel (e.trans (congrArg (_ + ·) ?_))
    symm
    apply ih (S := insert i S) (hb.trans (subset_insert _ _))
    · intro f g hc
      refine and_congr (hp _ _ (hc.sub (subset_insert _ _))) ?_
      exact exists_congr fun j => and_congr_right fun hj =>
        hc _ (mem_insert_of_mem (hb hj)) _ (mem_insert_self _ _)
    · rintro f ⟨hp',ht⟩
      obtain ⟨j,hj,hj'⟩ := hg _ hp'
      exact ⟨j,fun h => (mem_insert.mp h).elim (fun he => hj' (he.symm ▸ ht)) hj,hj'⟩
    · rintro f ⟨hp',ht⟩
      obtain ⟨j,hj,hj'⟩ := hh _ hp'
      exact ⟨j,fun h => (mem_insert.mp h).elim (fun he => hj' (he.symm ▸ ht)) hj,hj'⟩

omit [Fintype V] in
private lemma Concord.on_image (h : Concord G H S f g) (ha : A ⊆ S) :
    Moves G (A.image f) H (A.image g) (f.symm.trans g) := by
  constructor
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    simp
  · intro i hi j hj
    obtain ⟨a,ha',ea⟩ := mem_image.mp hi
    obtain ⟨b,hb',eb⟩ := mem_image.mp hj
    rw [← ea,← eb]
    simpa using h _ (ha ha') _ (ha hb')

omit [Fintype V] in
private lemma Moves.pull_eq (h : Moves K A G C f) : pull f C = A := by
  ext i
  rw [mem_pull,← h.mem]

private lemma Concord.frame (h : Concord G H S f g)
    (hx : Crown G univ C p r) (hy : Crown H univ D q s) (he : C.card = D.card)
    (ha : A ⊆ S) (hm : Moves K A G C f) : Moves K A H D g := by
  have hf := (h.sub ha).recognize hx hy he hm.pull_eq
  exact ⟨fun _ => by rw [← mem_pull,hf],
    fun _ hi _ hj => (hm.adj _ hi _ hj).trans (h _ (ha hi) _ (ha hj))⟩

private def region (J : Finset V) (L : V → Finset V) := J.biUnion L

private def Sample (K : SimpleGraph V) (A J : Finset V) (t : V → T) (L : V → Finset V)
    (G : SimpleGraph V) (C : Finset V) (f : V ≃ V) :=
  Moves K A G C f ∧ (∀ i ∉ J, L i = ∅) ∧
    ∀ i ∈ J, (∀ j ∈ L i, j ∈ A → j = i) ∧ Fits G ((L i).image f) (f i) (t i)

variable {L : V → Finset V}

omit [Fintype V] in
private lemma in_region {i j : V} (hi : i ∈ J) (hj : j ∈ L i) : j ∈ region J L :=
  mem_biUnion.mpr ⟨i,hi,hj⟩

private lemma Sample.move (h : Sample K A J t L G C f)
    (hx : Crown G univ C p r) (hy : Crown H univ D q s) (he : C.card = D.card)
    (hc : Concord G H (A ∪ region J L) f g) : Sample K A J t L H D g := by
  refine ⟨hc.frame hx hy he subset_union_left h.1,h.2.1,?_⟩
  intro i hi
  have e := (hc.on_image (A := L i) (fun _ hj => mem_union_right _ (in_region hi hj)))
    |>.transport (h.2.2 _ hi).2
  exact ⟨(h.2.2 _ hi).1,by simpa using e⟩

end

/-! ## Counting exact labels on a proper collection of occupied sites -/

section

open Finset
variable {V : Type} [Fintype V] {G H K : SimpleGraph V} {σ f g : V ≃ V}
  {S C D A J B : Finset V} {p q : V → V} {r s t : V → T}
  {L : V → Finset V} {i j : V}

private def occupied (C : Finset V) (r : V → T) := C.filter (fun x => r x ≠ tip)

private lemma Sample.track (h : Sample K A J t L G C f) (hc : Crown G univ C p r)
    (hj : J ⊆ A) (hi : i ∈ J) :
    (L i).image f ⊆ cell univ p (f i) := by
  have ht := (h.2.2 i hi).2
  have hh := ht.propagate (P := fun v => p v = f i) (by
    intro u _ v hv huv hu
    by_cases hvc : v ∈ C
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      rw [hc.fix _ hvc,(h.2.2 _ hi).1 _ hk ((h.1.mem _).mpr hvc)]
    exact (hc.locality (mem_univ v) hvc (mem_univ _) huv.symm).symm.trans hu)
    ht.mem (hc.fix _ ((h.1.mem _).mp (hj hi)))
  exact fun k hk => in_cell.mpr ⟨mem_univ k,hh k hk⟩

private lemma Sample.reaches (h : Sample K A J t L G C f) (hc : Crown G univ C p r)
    (hj : J ⊆ A) (hi : i ∈ region J L) : p (f i) ∈ J.image f := by
  obtain ⟨j,hj',hi⟩ := mem_biUnion.mp hi
  exact mem_image.mpr ⟨j,hj', (in_cell.mp (h.track hc hj hj' (mem_image_of_mem _ hi))).2.symm⟩

private lemma sample_spare (t : V → T) (K : SimpleGraph V) (L : V → Finset V)
    (hc : Crown G univ C p r) (hj : J ⊆ A) (hn : J.card < (occupied C r).card) :
    Spare G (A ∪ region J L) (region J L) (Sample K A J t L G C) := by
  intro f hf
  obtain ⟨i,hi,hne⟩ : ∃ i ∈ occupied C r, i ∉ J.image f := by
    by_contra! he
    have hh := card_le_card (show occupied C r ⊆ J.image f from fun _ => he _)
    exact hn.not_ge (hh.trans card_image_le)
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  obtain ⟨v,_,hv,hp⟩ := hc.has_leaf hi ht
  obtain ⟨j,rfl⟩ := f.surjective v
  have h₀ : f j ∉ C := by
    intro hj'
    have := hc.core_deg hj'
    omega
  refine ⟨j,fun h => ?_,?_⟩
  · rcases mem_union.mp h with h|h
    · exact h₀ ((hf.1.mem _).mp h)
    exact hne (hp ▸ hf.reaches hc hj h)
  rintro ⟨k,hk,hkj⟩
  have he := (hc.locality (mem_univ _) h₀ (mem_univ _) hkj.symm).trans hp
  exact hne (he ▸ hf.reaches hc hj hk)

private def bundle (J : Finset V) (p : V → V) (f : V ≃ V) (i : V) : Finset V :=
  if i ∈ J then pull f (cell univ p (f i)) else ∅

private def Request (K : SimpleGraph V) (A J : Finset V) (t : V → T)
    (G : SimpleGraph V) (C : Finset V) (r : V → T) (f : V ≃ V) :=
  Moves K A G C f ∧ ∀ i ∈ J, t i = r (f i)

private lemma Sample.full (h : Sample K A J t L G C f) (hc : Crown G univ C p r)
    (hj : J ⊆ A) (he : ∀ j ∈ (univ \ (A ∪ region J L)), ¬ Touch G (region J L) f j)
    (hi : i ∈ J) : (L i).image f = cell univ p (f i) := by
  have hm := (h.1.mem i).mp (hj hi)
  have hk := hc.fits _ hm
  apply Finset.Subset.antisymm (h.track hc hj hi)
  have hw := (h.2.2 _ hi).2.mem
  have h₁ : ∀ v ∈ cell univ p (f i), v ∈ (L i).image f := by
    apply hk.propagate (P := fun v => v ∈ (L i).image f) _ hk.mem hw
    intro u _ v hv huv hu
    obtain ⟨m,hm',rfl⟩ := mem_image.mp hu
    obtain ⟨n,rfl⟩ := f.surjective v
    have hp := (in_cell.mp hv).2
    have hn : n ∈ A ∪ region J L := by
      by_contra hn
      exact he n (mem_sdiff.mpr ⟨mem_univ _,hn⟩) ⟨m,in_region hi hm',huv⟩
    rcases mem_union.mp hn with hn|hn
    · have h' := (hc.fix _ ((h.1.mem _).mp hn)).symm.trans hp
      rw [h']
      exact hw
    obtain ⟨l,hl,hn⟩ := mem_biUnion.mp hn
    have h' := f.injective ((in_cell.mp (h.track hc hj hl (mem_image_of_mem f hn))).2.symm.trans hp)
    subst l
    exact mem_image_of_mem _ hn
  exact fun _ hv => h₁ _ hv

private def ClosedSample (K : SimpleGraph V) (A J : Finset V) (t : V → T)
    (G : SimpleGraph V) (C : Finset V) (L : V → Finset V) :=
  Halt G (region J L) (univ \ (A ∪ region J L)) (Sample K A J t L G C)

private lemma closed_iff (hc : Crown G univ C p r) (hj : J ⊆ A) :
    ClosedSample K A J t G C L f ↔ Request K A J t G C r f ∧ bundle J p f = L := by
  constructor
  · rintro ⟨h,he⟩
    refine ⟨⟨h.1,?_⟩,?_⟩
    · intro i hi
      have h' := (h.2.2 _ hi).2
      rw [h.full hc hj he hi] at h'
      exact h'.unique (hc.fits _ ((h.1.mem _).mp (hj hi)))
    · ext i j
      by_cases hi : i ∈ J
      · rw [bundle,if_pos hi,mem_pull,← h.full hc hj he hi]
        simp
      rw [bundle,if_neg hi,h.2.1 _ hi]
  rintro ⟨⟨h,ht⟩,rfl⟩
  have hb (i) (hi : i ∈ J) (j) :
      j ∈ bundle J p f i ↔ p (f j) = f i := by
    rw [bundle,if_pos hi,mem_pull,in_cell,and_iff_right (mem_univ _)]
  refine ⟨⟨h,fun i hi => if_neg hi,?_⟩,?_⟩
  · intro i hi
    refine ⟨fun j hj hj' =>
      f.injective ((hc.fix _ ((h.mem _).mp hj')).symm.trans ((hb i hi j).mp hj)),?_⟩
    have h' : (bundle J p f i).image f = cell univ p (f i) := by
      ext v
      obtain ⟨n,rfl⟩ := f.surjective v
      simp [hb _ hi,in_cell]
    rw [h',ht _ hi]
    exact hc.fits _ ((h.mem _).mp (hj hi))
  intro j hj
  have hn := (mem_sdiff.mp hj).2
  have hj' : f j ∉ C := fun h' => hn (mem_union_left _ ((h.mem _).mpr h'))
  rintro ⟨k,hk,ha⟩
  obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
  exact hn (mem_union_right _ (in_region hi ((hb i hi j).mpr
    ((hc.locality (mem_univ _) hj' (mem_univ _) ha.symm).symm.trans ((hb _ hi _).mp hk)))))

private lemma tally_fiber {α : Type} [Fintype α] (P : (V ≃ V) → Prop) (F : (V ≃ V) → α) :
    ∑ a, tally (fun f => P f ∧ F f = a) = tally P := by
  unfold tally
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : P f <;> simp [h,eq_comm]

private lemma closed_sum (K : SimpleGraph V) (t : V → T) (hc : Crown G univ C p r) (hj : J ⊆ A) :
    ∑ L, tally (ClosedSample K A J t G C L) = tally (Request K A J t G C r) := by
  rw [← tally_fiber _ (bundle J p)]
  apply Finset.sum_congr rfl
  intro L _
  congr 1
  ext f
  exact closed_iff hc hj

/-- All joint distributions of exact tree labels on fewer sites than the
number of occupied sites are determined by the original vertex deck. -/
private theorem MatchDeck.query (hd : MatchDeck G H σ) (K : SimpleGraph V) (t : V → T)
    (hc : Crown G univ C p r) (hd' : Crown H univ D q s) (he : C.card = D.card)
    (hj : J ⊆ A) (hn : J.card < (occupied C r).card) (hn' : J.card < (occupied D s).card) :
    tally (Request K A J t G C r) = tally (Request K A J t H D s) := by
  rw [← closed_sum K t hc hj,← closed_sum K t hd' hj]
  apply Finset.sum_congr rfl
  intro L _
  apply hd.halt _ subset_union_right _ (sample_spare t K L hc hj hn)
    (sample_spare t K L hd' hj hn')
  exact fun _ _ hh => ⟨fun h => h.move hc hd' he hh,fun h => h.move hd' hc he.symm hh.symm⟩

end

/-! ## Counting placements with both matches and mismatches -/

section

open Finset
variable {V : Type} [Fintype V] {G H K : SimpleGraph V} {σ f g : V ≃ V}
  {C D A J B M N U : Finset V} {p q : V → V} {r s t : V → T}
  {i j : V}

omit [Fintype V] in
private lemma occ_sub : occupied C r ⊆ C := filter_subset _ _

omit [Fintype V] in
private lemma occ_mem : i ∈ occupied C r ↔ i ∈ C ∧ r i ≠ tip := mem_filter

omit [Fintype V] in
private lemma size_eq (he : labels C r = labels D s) : C.card = D.card :=
  by simpa [labels] using congrArg Multiset.card he

omit [Fintype V] in
private lemma count_eq (he : labels C r = labels D s) (P : T → Prop) :
    (C.filter (fun i => P (r i))).card = (D.filter (fun i => P (s i))).card := by
  have h := congrArg (fun l : Multiset T => Multiset.card (l.filter P)) he
  simp only [labels,Multiset.filter_map,Multiset.card_map] at h
  exact h

omit [Fintype V] in
private lemma occ_eq (he : labels C r = labels D s) :
    (occupied C r).card = (occupied D s).card := by
  convert count_eq he (· ≠ tip) using 1 <;> congr 1 <;> ext <;> simp [occupied]

private def Test (K : SimpleGraph V) (A M N : Finset V) (t : V → T)
    (G : SimpleGraph V) (C : Finset V) (r : V → T) :=
  fun f => Request K A M t G C r f ∧ ∀ i ∈ N, t i ≠ r (f i)

private def score (K : SimpleGraph V) (A : Finset V) (t : V → T)
    (G : SimpleGraph V) (C : Finset V) (r : V → T) (M N : Finset V) :=
  tally (Test K A M N t G C r)

private lemma score_cut (K : SimpleGraph V) (A : Finset V) (t : V → T)
    (G : SimpleGraph V) (C : Finset V) (r : V → T) (M N : Finset V) (i : V) :
    score K A t G C r M N = score K A t G C r M (insert i N) +
      score K A t G C r (insert i M) N := by
  unfold score
  rw [tally_split _ (fun f => t i = r (f i))]
  unfold Test Request
  simp only [Finset.forall_mem_insert,and_assoc,and_comm,and_left_comm,ne_eq]

private lemma MatchDeck.scores (hd : MatchDeck G H σ)
    (hc : Crown G univ C p r) (hd' : Crown H univ D q s) (he : labels C r = labels D s)
    (hs : M ∪ N ⊆ occupied C r) (hn : (M ∪ N).card < (occupied C r).card) :
    score G C r G C r M N = score G C r H D s M N := by
  induction N using Finset.induction_on generalizing M with
  | empty =>
    rw [union_empty] at hs hn
    unfold score Test
    simpa using hd.query G r hc hd' (size_eq he) (hs.trans occ_sub) hn
      (hn.trans_eq (occ_eq he))
  | insert i N _ ih =>
    have h := ih (M := M) (by exact (union_subset_union (Finset.Subset.refl _)
      (subset_insert _ _)).trans hs) (lt_of_le_of_lt (card_le_card
        (union_subset_union (Finset.Subset.refl M) (subset_insert i N))) hn)
    rw [union_insert] at hs hn
    have h' := ih (M := insert i M) (by rwa [insert_union]) (by rwa [insert_union])
    rw [score_cut _ _ _ _ _ _ _ _ i,score_cut _ _ _ H _ _ _ _ i,h'] at h
    exact Nat.add_right_cancel h

omit [Fintype V] in
private lemma Request.align (h : Request G C (occupied C r) r H D s f)
    (he : labels C r = labels D s) : Align G C r H D s := by
  have hs : (occupied C r).image f ⊆ occupied D s := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact occ_mem.mpr ⟨(h.1.mem _).mp (occ_sub hj),fun e =>
      (occ_mem.mp hj).2 ((h.2 _ hj).trans e)⟩
  have h' := eq_of_subset_of_card_le hs
    (by rw [card_image_of_injective _ f.injective,occ_eq he])
  refine ⟨f,h.1,?_⟩
  intro i hi
  by_cases hn : r i = tip
  · rw [hn]
    by_contra hn'
    have hi' := occ_mem.mpr ⟨(h.1.mem _).mp hi,Ne.symm hn'⟩
    rw [← h'] at hi'
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hi'
    exact (occ_mem.mp hj).2 (f.injective hj' ▸ hn)
  exact h.2 _ (occ_mem.mpr ⟨hi,hn⟩)

private def stabilizerCount (G : SimpleGraph V) (C : Finset V) (r : V → T) :=
  score G C r G C r (occupied C r) ∅

private lemma stabilizerCount_pos (G : SimpleGraph V) (C : Finset V) (r : V → T) : 0 < stabilizerCount G C r := by
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl V,mem_univ _,?_⟩
  rw [if_pos]
  · exact Nat.zero_lt_one
  exact ⟨⟨⟨fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩,fun _ _ => rfl⟩,by simp⟩

end

/-! ## An exponential lower bound on the number of distinct placements -/

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ : V ≃ V}
  {C D M N U : Finset V} {p q : V → V} {r s : V → T}

/-- On the last site the discrepancy changes sign when a match is changed
to a mismatch. -/
private lemma MatchDeck.shift (hd : MatchDeck G H σ)
    (hc : Crown G univ C p r) (hd' : Crown H univ D q s) (he : labels C r = labels D s)
    (hno : ¬ Align G C r H D s) (hu : M ∪ N = occupied C r) (hdis : Disjoint M N) :
    score G C r G C r M N + stabilizerCount G C r = score G C r H D s M N ∨
    score G C r H D s M N + stabilizerCount G C r = score G C r G C r M N := by
  induction N using Finset.induction_on generalizing M with
  | empty =>
    rw [union_empty] at hu
    subst M
    have hz : score G C r H D s (occupied C r) ∅ = 0 :=
      Finset.sum_eq_zero (fun _ _ => if_neg (fun h => hno (h.1.align he)))
    right
    rw [hz,zero_add]
    rfl
  | insert i N hi ih =>
    have hn : i ∉ M := fun hm => disjoint_left.mp hdis hm (mem_insert_self _ _)
    have hN : Disjoint M N :=
      hdis.mono_right (subset_insert i _)
    rw [union_insert] at hu
    have hlt : M ∪ N ⊂ occupied C r := by
      rw [← hu]
      exact ssubset_insert (by simp [hn,hi])
    have e := hd.scores hc hd' he hlt.1 (card_lt_card hlt)
    have ih' := ih (M := insert i M) (by rwa [insert_union]) (disjoint_insert_left.mpr ⟨hi,hN⟩)
    rw [score_cut _ _ _ _ _ _ _ _ i,score_cut _ _ _ H _ _ _ _ i] at e
    omega

private lemma scores_expand (G H : SimpleGraph V) (C D : Finset V) (r s : V → T)
    (U M N : Finset V) (k : ℕ)
    (h : ∀ A B, A ∪ B = U → Disjoint A B →
      k ≤ score G C r G C r A B + score G C r H D s A B)
    (hs : M ∪ N ⊆ U) (hd : Disjoint M N) :
    2 ^ (U \ (M ∪ N)).card * k ≤ score G C r G C r M N + score G C r H D s M N := by
  generalize hx : U \ (M ∪ N) = X
  induction X using Finset.induction_on generalizing M N with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    exact h _ _ (Finset.Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp hx)) hd
  | insert i X hi ih =>
    have hh := mem_sdiff.mp (show i ∈ U \ (M ∪ N) by rw [hx]; exact mem_insert_self _ _)
    have hh' : insert i (M ∪ N) ⊆ U := insert_subset hh.1 hs
    have h₀ : U \ insert i (M ∪ N) = X := by
      have eq : U \ insert i (M ∪ N) = (U \ (M ∪ N)).erase i := by
        ext j
        simp only [mem_erase,mem_sdiff,mem_insert]
        tauto
      rw [eq,hx,erase_insert hi]
    have h₁ := ih (insert i M) N (by rwa [insert_union])
      (disjoint_insert_left.mpr ⟨fun h => hh.2 (mem_union_right _ h),hd⟩) (by rwa [insert_union])
    have h₂ := ih M (insert i N) (by rwa [union_insert])
      (disjoint_insert_right.mpr ⟨fun h => hh.2 (mem_union_left _ h),hd⟩) (by rwa [union_insert])
    rw [score_cut _ _ _ _ _ _ _ _ i,score_cut _ _ _ H _ _ _ _ i,
      card_insert_of_notMem hi,pow_succ,mul_right_comm]
    omega

private def coreCount (G : SimpleGraph V) (C : Finset V) (H : SimpleGraph V) (D : Finset V) :=
  tally (Moves G C H D)

private lemma score_empty (G H : SimpleGraph V) (C D : Finset V) (r s : V → T) :
    score G C r H D s ∅ ∅ = coreCount G C H D := by
  unfold score Test Request coreCount
  simp

private theorem MatchDeck.exponential (hd : MatchDeck G H σ)
    (hc : Crown G univ C p r) (hd' : Crown H univ D q s) (he : labels C r = labels D s)
    (hno : ¬ Align G C r H D s) :
    2 ^ (occupied C r).card * stabilizerCount G C r ≤ coreCount G C G C + coreCount G C H D := by
  have h (A B : Finset V) (hu : A ∪ B = occupied C r) (hs : Disjoint A B) :
      stabilizerCount G C r ≤ score G C r G C r A B + score G C r H D s A B := by
    have := hd.shift hc hd' he hno hu hs
    omega
  simpa only [empty_union,sdiff_empty,score_empty] using
    scores_expand G H C D r s (occupied C r) ∅ ∅ _ h (by simp) (by simp)

end

/-! ## Moving one whole attachment to a bare site -/

section

open Finset
variable {V : Type} {G H : SimpleGraph V} {σ f : V ≃ V}
  {C D M N U : Finset V} {p q : V → V} {r s : V → T}
  {x y : V} {a : T}

private def select (C : Finset V) (r : V → T) (P : T → Prop) := C.filter fun i => P (r i)

private lemma selected {P : T → Prop} : x ∈ select C r P ↔ x ∈ C ∧ P (r x) := mem_filter

private lemma move_class (h : Moves G C H D f) (he : labels C r = labels D s) (P : T → Prop)
    (hp : ∀ i ∈ C, P (r i) → P (s (f i))) (hx : x ∈ C) : P (r x) ↔ P (s (f x)) := by
  have hs : (select C r P).image f ⊆ select D s P := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hi' := selected.mp hi
    exact selected.mpr ⟨(h.mem _).mp hi'.1,hp _ hi'.1 hi'.2⟩
  have heq : (select C r P).image f = select D s P :=
    eq_of_subset_of_card_le hs (by
      rw [card_image_of_injective _ f.injective]
      exact (count_eq he P).ge)
  refine ⟨hp _ hx,fun h' => ?_⟩
  have h₁ := (selected (P := P) (r := s)).mpr ⟨(h.mem _).mp hx,h'⟩
  rw [← heq] at h₁
  obtain ⟨j,hj,hj'⟩ := mem_image.mp h₁
  exact (f.injective hj') ▸ (selected.mp hj).2

private def Trade (G : SimpleGraph V) (C : Finset V) (r : V → T)
    (H : SimpleGraph V) (D : Finset V) (s : V → T) (x y : V) (f : V ≃ V) :=
  Moves G C H D f ∧ x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ s (f x) = r y ∧ s (f y) = r x ∧
    ∀ i ∈ C, i ≠ x → i ≠ y → s (f i) = r i

private lemma Test.blank (h : Test G C (occupied C r \ N) N r H D s f)
    (he : labels C r = labels D s) (ha : ∀ i ∈ N, i ∈ C ∧ r i = a)
    (hx : x ∈ N) : s (f x) = tip := by
  have ht : ∀ i ∈ C, (r i ≠ tip ∧ r i ≠ a) → s (f i) ≠ tip ∧ s (f i) ≠ a := by
    intro i hi h'
    rw [← h.1.2 _ (mem_sdiff.mpr ⟨occ_mem.mpr ⟨hi,h'.1⟩,fun hh => h'.2 (ha i hh).2⟩)]
    exact h'
  have h₁ := move_class h.1.1 he (fun w => w ≠ tip ∧ w ≠ a) ht (ha _ hx).1
  have h₂ := h.2 _ hx
  rw [(ha _ hx).2] at h₁ h₂
  by_contra hn
  exact (h₁.mpr ⟨hn,Ne.symm h₂⟩).2 rfl

private lemma Test.trade (h : Test G C (occupied C r \ {x}) {x} r H D s f)
    (he : labels C r = labels D s) (hx : x ∈ occupied C r) :
    ∃ y, Trade G C r H D s x y f ∧ r y = tip := by
  have hcx := occ_sub hx
  have hx' := h.blank he (a := r x) (by simpa using hcx) (mem_singleton_self _)
  have hs : (occupied C r \ {x}).image f ⊆ occupied D s := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨h₁,h₂⟩ := occ_mem.mp (mem_sdiff.mp hj).1
    exact occ_mem.mpr ⟨(h.1.1.mem _).mp h₁,by rwa [← h.1.2 _ hj]⟩
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ occupied D s, z ∉ (occupied C r \ {x}).image f := by
    by_contra! hh
    have hle := card_le_card (show occupied D s ⊆ (occupied C r \ {x}).image f from
      fun _ => hh _)
    rw [card_image_of_injective _ f.injective,← occ_eq he,sdiff_singleton_eq_erase] at hle
    have := card_erase_add_one hx
    omega
  obtain ⟨y,rfl⟩ := f.surjective z
  have hy := (h.1.1.mem y).mpr (occ_sub hz)
  have hne : x ≠ y := by
    intro h'
    subst y
    exact (occ_mem.mp hz).2 hx'
  have hy' : r y = tip := by
    by_contra hh
    exact hz' (mem_image_of_mem _ (mem_sdiff.mpr
      ⟨occ_mem.mpr ⟨hy,hh⟩,by simpa using Ne.symm hne⟩))
  have heq : insert (f y) ((occupied C r \ {x}).image f) = occupied D s := by
    apply eq_of_subset_of_card_le (insert_subset hz hs)
    rw [card_insert_of_notMem hz',card_image_of_injective _ f.injective,← occ_eq he,
      sdiff_singleton_eq_erase,card_erase_add_one hx]
  have hrest : ∀ i ∈ C, i ≠ x → i ≠ y → s (f i) = r i := by
    intro i hi hix hiy
    by_cases hi' : r i = tip
    · rw [hi']
      by_contra hn
      have hm := (occ_mem (r := s)).mpr ⟨(h.1.1.mem _).mp hi,hn⟩
      rw [← heq] at hm
      obtain ⟨j,hj,hj'⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left (f.injective.ne hiy))
      exact (occ_mem.mp (mem_sdiff.mp hj).1).2 ((f.injective hj') ▸ hi')
    exact (h.1.2 _ (mem_sdiff.mpr ⟨occ_mem.mpr ⟨hi,hi'⟩,by simpa using hix⟩)).symm
  refine ⟨y,⟨h.1.1,hcx,hy,hne,hx'.trans hy'.symm,?_,hrest⟩,hy'⟩
  by_contra hh
  have h' := move_class h.1.1 he (fun t => t ≠ r x) (by
    intro i hi hix
    by_cases hiy : i = y
    · rwa [hiy]
    rwa [hrest i hi (fun e => hix (congrArg r e)) hiy]) hcx
  exact h'.mpr (by rw [hx']; exact Ne.symm (occ_mem.mp hx).2) rfl

variable [Fintype V]

private lemma count_pos {P : (V ≃ V) → Prop} (h : 0 < tally P) : ∃ f, P f := by
  by_contra! hn
  simp [tally,hn] at h

private lemma MatchDeck.single (hd : MatchDeck G H σ)
    (hc : Crown G univ C p r) (hd' : Crown H univ D q s) (he : labels C r = labels D s)
    (hno : ¬ Align G C r H D s) (hx : x ∈ occupied C r) :
    ∃ y f, Trade G C r H D s x y f ∧ r y = tip := by
  have e := hd.scores (M := occupied C r \ {x}) (N := ∅) hc hd' he
    (by simp) (by
      rw [union_empty,sdiff_singleton_eq_erase]
      exact card_erase_lt_of_mem hx)
  rw [score_cut _ _ _ _ _ _ _ _ x,score_cut _ _ _ H _ _ _ _ x,
    sdiff_singleton_eq_erase,insert_erase hx] at e
  have hz : score G C r H D s (occupied C r) ∅ = 0 :=
    Finset.sum_eq_zero (fun _ _ => if_neg (fun h => hno (h.1.align he)))
  have hh : 0 < score G C r H D s (occupied C r \ {x}) {x} := by
    have h₀ : 0 < score G C r G C r (occupied C r) ∅ := stabilizerCount_pos _ _ _
    rw [sdiff_singleton_eq_erase]
    change 0 < score G C r H D s ((occupied C r).erase x) (insert x ∅)
    omega
  obtain ⟨f,hf⟩ := count_pos hh
  obtain ⟨y,hy⟩ := hf.trade he hx
  exact ⟨y,_,hy⟩

private lemma MatchDeck.mask (hd : MatchDeck G H σ)
    (hc : Crown G univ C p r) (hd' : Crown H univ D q s) (he : labels C r = labels D s)
    (hno : ¬ Align G C r H D s) (hn : N ⊆ occupied C r) :
    (∃ f, Test G C (occupied C r \ N) N r G C r f) ∨
      (∃ f, Test G C (occupied C r \ N) N r H D s f) := by
  have hh := hd.shift (M := occupied C r \ N) (N := N) hc hd' he hno
    (sdiff_union_of_subset hn) sdiff_disjoint
  have h₀ := stabilizerCount_pos G C r
  rcases hh with hh|hh
  · right
    apply count_pos
    change 0 < score G C r H D s (occupied C r \ N) N
    omega
  left
  apply count_pos
  change 0 < score G C r G C r (occupied C r \ N) N
  omega

end

/-! ## Paths in a 2-regular connected core -/

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S A B C D : Finset V}
  {p : V → V} {r : V → T} {f : V ≃ V} {x y z : V} {a : T}

private structure Round (G : SimpleGraph V) (C : Finset V) : Prop where
  two : ∀ i ∈ C, (nbr G C i).card = 2
  reach : ∀ A ⊆ C, A.Nonempty → (∀ i ∈ A, ∀ j ∈ C, G.Adj i j → j ∈ A) → C ⊆ A

private lemma Crown.round [Fintype V] (hc : Crown G univ C p r) (hg : G.Connected)
    (ht : ∀ i ∈ C, (nbr G C i).card = 2) : Round G C := by
  refine ⟨ht,?_⟩
  rintro A hs ⟨i,hi⟩ he j hj
  by_contra hn
  obtain ⟨walk⟩ := hg.preconnected i j
  obtain ⟨u,hu,v,hv,ha⟩ := PartialTwoTree.walk_crosses_set {u | p u ∈ A}
    walk (by change p i ∈ A; rwa [hc.fix _ (hs hi)]) (by change p j ∉ A; rwa [hc.fix _ hj])
  change p u ∈ A at hu
  change p v ∉ A at hv
  obtain ⟨h₁,h₂⟩ := hc.apart _ (mem_univ _) _ (mem_univ _) ha (fun e => hv (e ▸ hu))
  rw [hc.fix _ h₁] at hu
  rw [hc.fix _ h₂] at hv
  exact hv (he _ hu _ h₂ ha)

private lemma Round.go (h : Round G C) (hx : x ∈ C) (P : V → Prop)
    (hp : P x) (hs : ∀ i ∈ C, ∀ j ∈ C, G.Adj i j → P i → P j) :
    ∀ i ∈ C, P i := by
  have he := h.reach (C.filter P) (filter_subset _ _) ⟨_,mem_filter.mpr ⟨hx,hp⟩⟩
    (fun _ hi _ hj ha => mem_filter.mpr
      ⟨hj,hs _ (mem_filter.mp hi).1 _ hj ha (mem_filter.mp hi).2⟩)
  exact fun i hi => (mem_filter.mp (he hi)).2

private lemma Round.less (h : Round G C) (hs : S ⊂ C) (hne : S.Nonempty) :
    (∑ i ∈ S, (nbr G S i).card) < 2 * S.card := by
  obtain ⟨i,hi,j,hj,ha,hn⟩ : ∃ i ∈ S, ∃ j ∈ C, G.Adj i j ∧ j ∉ S := by
    by_contra! he
    exact hs.2 (h.reach _ hs.1 hne he)
  have hl : nbr G S i ⊂ nbr G C i := by
    refine ⟨nbr_le _ _ hs.1,fun hh => ?_⟩
    exact hn (mem_filter.mp (hh (mem_filter.mpr ⟨hj,ha⟩))).1
  have he := Finset.sum_lt_sum (s := S) (f := fun i => (nbr G S i).card)
    (g := fun i => (nbr G C i).card)
    (fun i _ => card_le_card (nbr_le _ i hs.1)) ⟨i,hi,card_lt_card hl⟩
  rw [sum_congr rfl (fun j hj => h.two _ (hs.1 hj)),sum_const,smul_eq_mul,mul_comm] at he
  exact he

private lemma Round.step (h : Round G C) (hs : S ⊂ C) (hA : A ⊆ S) (hp : Fits G A x a)
    (hy : y ∈ S) (hy' : y ∉ A) : (nbr G A y).card ≤ 1 := by
  have h₁ := h.less (S := insert y A)
    ⟨insert_subset (hs.1 hy) (hA.trans hs.1),fun hh => hs.2 (hh.trans (insert_subset hy hA))⟩
    (insert_nonempty _ _)
  have h₂ := erase_sum G (mem_insert_self y A)
  rw [erase_insert hy'] at h₂
  have h₃ : nbr G (insert y A) y = nbr G A y := by
    ext j
    by_cases hj : j = y
    · simp [nbr,hj]
    simp [nbr,hj]
  rw [sum_insert hy',h₃,card_insert_of_notMem hy'] at h₁
  rw [h₃] at h₂
  have h₄ := hp.sum_degree
  omega

private def Piece (G : SimpleGraph V) (A S : Finset V) :=
  A ⊆ S ∧ ∀ i ∈ A, ∀ j ∈ S, G.Adj i j → j ∈ A

private lemma Round.piece (h : Round G C) (hs : S ⊂ C) (hx : x ∈ S) :
    ∃ A a, Piece G A S ∧ Fits G A x a := by
  let L := S.powerset.filter (fun A => ∃ a, Fits G A x a)
  have hl : L.Nonempty :=
    ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),_,.one x⟩⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image L Finset.card hl
  obtain ⟨hA,a,hp⟩ := mem_filter.mp hA
  have he := mem_powerset.mp hA
  refine ⟨A,a,⟨he,?_⟩,hp⟩
  intro i hi j hj hij
  by_contra hn
  have hh := h.step hs he hp hj hn
  have hk : Link G A {j} i j := by
    refine ⟨by simp [hn],?_⟩
    intro u hu v hv
    rw [mem_singleton] at hv
    subst v
    exact ⟨fun ha => ⟨card_le_one_iff.mp hh (mem_filter.mpr ⟨hu,ha.symm⟩)
      (mem_filter.mpr ⟨hi,hij.symm⟩),rfl⟩,fun h => h.1.symm ▸ hij⟩
  obtain ⟨_,hq⟩ := hp.reroot hi
  obtain ⟨b,hb⟩ := (hq.join (.one j) hk).reroot (mem_union_left _ hp.mem)
  have hm := hmax (A ∪ {j}) (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset he (singleton_subset_iff.mpr hj)),b,hb⟩)
  rw [card_union_of_disjoint hk.sep,card_singleton] at hm
  omega

private def across (G : SimpleGraph V) (A B : Finset V) :=
  ∑ i ∈ A, (nbr G B i).card

private lemma across_sym (G : SimpleGraph V) (A B : Finset V) : across G A B = across G B A := by
  unfold across nbr
  simp only [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [G.adj_comm j i]

private lemma Round.out (h : Round G C) (hs : A ⊆ C) :
    (∑ i ∈ A, (nbr G A i).card) + across G A (C \ A) = 2 * A.card := by
  unfold across
  rw [← sum_add_distrib]
  have he (i) (hi : i ∈ A) : (nbr G A i).card + (nbr G (C \ A) i).card = 2 := by
    have hh := h.two _ (hs hi)
    rw [← union_sdiff_of_subset hs] at hh
    unfold nbr at hh
    rwa [filter_union,card_union_of_disjoint
      (Finset.disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))] at hh
  rw [sum_congr rfl he,sum_const,smul_eq_mul,mul_comm]

private lemma Round.other (h : Round G C) (hs : S ⊂ C) (hp : Fits G S x a) (hy : y ∈ C \ S) :
    ∃ b, Fits G (C \ S) y b := by
  have hs' : C \ S ⊂ C :=
    ⟨sdiff_subset,fun he => (mem_sdiff.mp (he (hs.1 hp.mem))).2 hp.mem⟩
  have ho := h.out hs.1
  have hp' := hp.sum_degree
  have hb : across G (C \ S) S = 2 := by rw [across_sym]; omega
  have ha := h.out hs'.1
  rw [Finset.sdiff_sdiff_eq_self hs.1,hb] at ha
  obtain ⟨A,b,hsA,hq⟩ := h.piece hs' hy
  have hh : A = C \ S := by
    apply Finset.Subset.antisymm hsA.1
    by_contra hn
    obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
    let B := (C \ S) \ A
    have hsB : B ⊆ C \ S := sdiff_subset
    have hh := h.less (S := B) ⟨hsB.trans hs'.1,fun h => hs'.2 (h.trans hsB)⟩
      ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩⟩
    have hA (i) (hi : i ∈ A) : nbr G (C \ S) i = nbr G A i :=
      Finset.Subset.antisymm (fun j hj => by
        obtain ⟨hj,ha⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hsA.2 _ hi _ hj ha,ha⟩) (nbr_le _ _ hsA.1)
    have hB (i) (hi : i ∈ B) : nbr G (C \ S) i = nbr G B i :=
      Finset.Subset.antisymm (fun j hj => by
        obtain ⟨hj,ha⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,fun hu =>
          (mem_sdiff.mp hi).2 (hsA.2 _ hu _ (hsB hi) ha.symm)⟩,ha⟩) (nbr_le _ _ hsB)
    have e₁ := Finset.sum_sdiff hsA.1 (f := fun i => (nbr G (C \ S) i).card)
    rw [sum_congr (s₁ := A) rfl (fun i hi => congrArg Finset.card (hA i hi)),
      sum_congr (s₁ := B) rfl (fun i hi => congrArg Finset.card (hB i hi))] at e₁
    have e₂ := hq.sum_degree
    have e₃ : B.card + A.card = (C \ S).card := card_sdiff_add_card_eq_card hsA.1
    omega
  exact ⟨_,hh ▸ hq⟩

end

/-! ## Completing a path to a cycle -/

section

open Finset
variable {V : Type} {G H : SimpleGraph V} {S A B C D : Finset V}
  {f g : V ≃ V} {x y i j : V} {a b : T}

private def border (G : SimpleGraph V) (A B : Finset V) :=
  (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)

private lemma border_mem : (i,j) ∈ border G A B ↔ i ∈ A ∧ j ∈ B ∧ G.Adj i j := by
  simp [border, and_assoc]

private lemma border_size (G : SimpleGraph V) (A B : Finset V) :
    (border G A B).card = across G A B := by
  unfold border across nbr
  simp only [Finset.card_filter,Finset.sum_product]

private lemma Round.border (h : Round G C) (hs : A ⊆ C) (hp : Fits G A x a) :
    (LeafRec.border G A (C \ A)).card = 2 := by
  rw [border_size]
  have := hp.sum_degree
  have := h.out hs
  omega

private lemma more_neighbors (G : SimpleGraph V) (B : Finset V) (i x y : V)
    (hy : y ∈ B) (he : G.Adj x y) :
    (if i = x then 1 else 0) < (nbr G B i).card ↔
      ∃ v ∈ B, G.Adj i v ∧ (i,v) ≠ (x,y) := by
  by_cases hi : i = x
  · subst i
    rw [if_pos rfl]
    have hy' : y ∈ nbr G B x := mem_filter.mpr ⟨hy,he⟩
    have e : 1 < (nbr G B x).card ↔ 0 < ((nbr G B x).erase y).card := by
      have := card_erase_add_one hy'
      omega
    rw [e,card_pos]
    simp [Finset.Nonempty,nbr,and_comm,and_left_comm]
  rw [if_neg hi,card_pos]
  simp [Finset.Nonempty,nbr,hi]

private lemma cross_iff (hs : (border G A B).card = 2) (hx : x ∈ A) (hy : y ∈ B)
    (hxy : G.Adj x y) (hi : i ∈ A) (hj : j ∈ B) :
    G.Adj i j ↔ (i = x ∧ j = y) ∨
      ((if i = x then 1 else 0) < (nbr G B i).card ∧
       (if j = y then 1 else 0) < (nbr G A j).card) := by
  rw [more_neighbors _ _ _ _ _ hy hxy,more_neighbors _ _ _ _ _ hx hxy.symm]
  have eq (u v : V) : (u,v) = (y,x) ↔ (v,u) = (x,y) := by simp [and_comm]
  constructor
  · intro ha
    by_cases he : i = x ∧ j = y
    · exact .inl he
    have hn : (i,j) ≠ (x,y) := by simpa using he
    exact .inr ⟨⟨_,hj,ha,hn⟩,_,hi,ha.symm,mt (eq _ _).mp hn⟩
  rintro (⟨rfl,rfl⟩|⟨⟨v,hv,ha,hn⟩,u,hu,hb,hn'⟩)
  · exact hxy
  have hle : ((border G A B).erase (x,y)).card ≤ 1 := by
    have := card_erase_add_one (border_mem.mpr ⟨hx,hy,hxy⟩)
    omega
  have he := card_le_one_iff.mp hle
    (mem_erase.mpr ⟨hn,border_mem.mpr ⟨hi,hv,ha⟩⟩)
    (mem_erase.mpr ⟨mt (eq _ _).mpr hn',border_mem.mpr ⟨hu,hj,hb.symm⟩⟩)
  have hvj : v = j := congrArg Prod.snd he
  rwa [← hvj]

private lemma Round.split_degree (h : Round G C) (hs : A ⊆ C) (hi : i ∈ C) :
    (nbr G A i).card + (nbr G (C \ A) i).card = 2 := by
  have hh := h.two _ hi
  rw [← union_sdiff_of_subset hs] at hh
  unfold nbr at hh
  rwa [filter_union,card_union_of_disjoint
    (Finset.disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))] at hh

private lemma Round.close (hc : Round G C) (hd : Round H D) (hs : A ⊆ C) (ht : B ⊆ D)
    (hp : Fits G A x a) (hq : Fits H B (f x) b)
    (h₁ : Moves G A H B f) (h₂ : Moves G (C \ A) H (D \ B) f)
    (hy : y ∈ C \ A) (he : G.Adj x y) (he' : H.Adj (f x) (f y)) :
    Moves G C H D f := by
  have cross (i) (hi : i ∈ A) (j) (hj : j ∈ C \ A) :
      G.Adj i j ↔ H.Adj (f i) (f j) := by
    have hh := hc.split_degree hs (hs hi)
    have hk := hd.split_degree ht (ht ((h₁.mem _).mp hi))
    rw [h₁.degree hi] at hh
    have e₁ : (nbr G (C \ A) i).card = (nbr H (D \ B) (f i)).card := by omega
    have hh := hc.split_degree hs (mem_sdiff.mp hj).1
    have hk := hd.split_degree ht (mem_sdiff.mp ((h₂.mem _).mp hj)).1
    rw [h₂.degree hj] at hh
    have e₂ : (nbr G A j).card = (nbr H B (f j)).card := by omega
    rw [cross_iff (hc.border hs hp) hp.mem hy he hi hj,
      cross_iff (hd.border ht hq) hq.mem ((h₂.mem _).mp hy) he' ((h₁.mem _).mp hi)
        ((h₂.mem _).mp hj),e₁,e₂]
    simp
  constructor
  · intro i
    have h₃ := h₁.mem i
    have h₄ := h₂.mem i
    simp only [mem_sdiff] at h₄
    by_cases ha : i ∈ A
    · exact iff_of_true (hs ha) (ht (h₃.mp ha))
    simpa [ha,mt h₃.mpr ha] using h₄
  intro i hi j hj
  by_cases ha : i ∈ A
  · by_cases hb : j ∈ A
    · exact h₁.adj _ ha _ hb
    exact cross i ha j (mem_sdiff.mpr ⟨hj,hb⟩)
  have hi' := mem_sdiff.mpr ⟨hi,ha⟩
  by_cases hb : j ∈ A
  · rw [G.adj_comm,H.adj_comm]
    exact cross j hb i hi'
  exact h₂.adj _ hi' _ (mem_sdiff.mpr ⟨hj,hb⟩)

end

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {S A B C D : Finset V}
  {f g : V ≃ V} {x y z w i j : V} {a b : T}

private lemma Moves.patch (h : Moves G A H B f) (h₀ : Moves G C H D g)
    (hs : A ⊆ C) (ht : B ⊆ D) {t : V → V}
    (k : Maps G (C \ A) H (D \ B) t) :
    ∃ e : V ≃ V, Moves G A H B e ∧ Moves G (C \ A) H (D \ B) e ∧
      (∀ i ∈ A, e i = f i) ∧ (∀ i ∈ C \ A, e i = t i) := by
  let u := fun i => if i ∈ A then f i else if i ∈ C then t i else g i
  have h₁ (i) (hi : i ∈ A) : u i = f i := if_pos hi
  have h₂ (i) (hi : i ∈ C \ A) : u i = t i := by
    obtain ⟨hc,ha⟩ := mem_sdiff.mp hi
    simp [u,ha,hc]
  have h₃ (i) (hi : i ∉ C) : u i = g i := by simp [u,hi,mt (@hs i) hi]
  have hp (i) : (i ∈ A ↔ u i ∈ B) ∧ (i ∈ C ↔ u i ∈ D) := by
    by_cases ha : i ∈ A
    · rw [h₁ _ ha]
      exact ⟨h.mem i,iff_of_true (hs ha) (ht ((h.mem _).mp ha))⟩
    by_cases hc : i ∈ C
    · have h' := mem_sdiff.mpr ⟨hc,ha⟩
      obtain ⟨hd,hb⟩ := mem_sdiff.mp (k.mem _ h')
      rw [h₂ _ h']
      exact ⟨iff_of_false ha hb,iff_of_true hc hd⟩
    rw [h₃ _ hc]
    exact ⟨iff_of_false ha (fun hb => hc ((h₀.mem _).mpr (ht hb))),h₀.mem _⟩
  have hinj : Function.Injective u := by
    intro i j he
    have hi' := hp i
    rw [he,← (hp j).1,← (hp j).2] at hi'
    by_cases ha : i ∈ A
    · rw [h₁ _ ha,h₁ _ (hi'.1.mp ha)] at he
      exact f.injective he
    by_cases hc : i ∈ C
    · have hA := mem_sdiff.mpr ⟨hc,ha⟩
      have hB := mem_sdiff.mpr ⟨hi'.2.mp hc,mt hi'.1.mpr ha⟩
      rw [h₂ _ hA,h₂ _ hB] at he
      exact k.inj _ hA _ hB he
    rw [h₃ _ hc,h₃ _ (mt hi'.2.mpr hc)] at he
    exact g.injective he
  let e := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e,⟨fun i => (hp i).1,?_⟩,⟨fun i => ?_,?_⟩,h₁,h₂⟩
  · intro i hi j hj
    change G.Adj i j ↔ H.Adj (u i) (u j)
    rw [h₁ _ hi,h₁ _ hj]
    exact h.adj i hi j hj
  · simp only [mem_sdiff]
    exact and_congr (hp i).2 (not_congr (hp i).1)
  intro i hi j hj
  change G.Adj i j ↔ H.Adj (u i) (u j)
  rw [h₂ _ hi,h₂ _ hj]
  exact (k.adj _ hi _ hj).symm

omit [Fintype V] in
private lemma Round.rod (hc : Round G C) (hs : A ⊂ C) (hp : Fits G A x a)
    (hy : y ∈ C \ A) (he : G.Adj x y) : Fits G (C \ A) y (LeafRec.rod (C \ A).card) := by
  obtain ⟨b,hb⟩ := hc.other hs hp hy
  have h₁ : Thin G (C \ A) y := fun i hi _ =>
    (card_le_card (nbr_le _ _ sdiff_subset)).trans (hc.two _ (mem_sdiff.mp hi).1).le
  have h₂ : 0 < (nbr G A y).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hp.mem,he.symm⟩⟩
  have h₃ := hc.split_degree hs.1 (mem_sdiff.mp hy).1
  rw [hb.card,hb.rod_eq h₁ (by omega)]
  exact hb

private lemma Round.extend (hc : Round G C) (hd : Round H D) (h₀ : Moves G C H D g)
    (hs : A ⊆ C) (ht : B ⊆ D) (hp : Fits G A x a) (h : Moves G A H B f)
    (hy : y ∈ C \ A) (he : G.Adj x y) (hw : w ∈ D \ B) (he' : H.Adj (f x) w) :
    ∃ e : V ≃ V, Moves G C H D e ∧ (∀ i ∈ A, e i = f i) ∧ e y = w ∧
      Moves G (C \ A) H (D \ B) e := by
  have p₁ := hc.rod ⟨hs,fun hn =>
    (mem_sdiff.mp hy).2 (hn (mem_sdiff.mp hy).1)⟩ hp hy he
  have p₂ := hd.rod ⟨ht,fun hn =>
    (mem_sdiff.mp hw).2 (hn (mem_sdiff.mp hw).1)⟩ (h.transport hp) hw he'
  have e : (C \ A).card = (D \ B).card := by
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset ht,← h₀.image,← h.image,
      card_image_of_injective _ g.injective,card_image_of_injective _ f.injective]
  rw [e] at p₁
  obtain ⟨t,hm,hte⟩ := p₁.maps p₂
  obtain ⟨u,h₁,h₂,hu,hu'⟩ := h.patch h₀ hs ht hm
  have hu₀ := (hu' _ hy).trans hte
  refine ⟨u,hc.close hd hs ht hp (h₁.transport hp) h₁ h₂ hy he ?_,hu,hu₀,h₂⟩
  rw [hu _ hp.mem,hu₀]
  exact he'

omit [Fintype V] in
private lemma reflexive (G : SimpleGraph V) (A : Finset V) : Moves G A G A (Equiv.refl V) :=
  ⟨fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

private lemma Round.arc (hc : Round G C) (hx : x ∈ C) (hy : y ∈ C) (he : G.Adj x y)
    (hz : z ∈ C) (hw : w ∈ C) (he' : G.Adj z w) :
    ∃ f : V ≃ V, Moves G C G C f ∧ f x = z ∧ f y = w := by
  have hm : Moves G {x} G {z} (Equiv.swap x z) := by
    constructor
    · intro i
      rw [mem_singleton,mem_singleton]
      have h : Equiv.swap x z i = Equiv.swap x z x ↔ i = x :=
        (Equiv.swap x z).injective.eq_iff
      simpa using h.symm
    intro i hi j hj
    simp [mem_singleton.mp hi,mem_singleton.mp hj]
  obtain ⟨u,h,hx',hy',_⟩ := hc.extend hc (reflexive _ _)
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hz) (.one _) hm
    (mem_sdiff.mpr ⟨hy,by simpa using he.ne'⟩) he
    (mem_sdiff.mpr ⟨hw,by simpa using he'.ne'⟩) (by simpa using he')
  exact ⟨u,h,by simpa using hx' x (mem_singleton_self _),hy'⟩

end

/-! ## Automorphisms of a cycle -/

section

open Finset

variable {V : Type} {G : SimpleGraph V} {C : Finset V} {x y z w : V} {f g t : V ≃ V}

private lemma Round.either (h : Round G C) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hne : y ≠ z) (hw : w ∈ C)
    (hxw : G.Adj x w) : w = y ∨ w = z := by
  have hp : ({y,z} : Finset V) = nbr G C x := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨hy,hxy⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,hxz⟩))
    rw [h.two _ hx,card_pair hne]
  have hw' : w ∈ ({y,z} : Finset V) := hp.symm ▸ mem_filter.mpr ⟨hw,hxw⟩
  simpa using hw'

private lemma Round.fork (h : Round G C) (hx : x ∈ C) :
    ∃ y ∈ C, ∃ z ∈ C, G.Adj x y ∧ G.Adj x z ∧ y ≠ z := by
  obtain ⟨y,hy,z,hz,he⟩ := Finset.one_lt_card.mp (show 1 < (nbr G C x).card by rw [h.two _ hx]; decide)
  obtain ⟨hy,h₁⟩ := mem_filter.mp hy
  obtain ⟨hz,h₂⟩ := mem_filter.mp hz
  exact ⟨y,hy,z,hz,h₁,h₂,he⟩

private lemma Round.pin (h : Round G C) (hf : Moves G C G C f) (hg : Moves G C G C g)
    (hx : x ∈ C) (hy : y ∈ C) (he : G.Adj x y) (h₁ : f x = g x) (h₂ : f y = g y) :
    ∀ i ∈ C, f i = g i := by
  let P (i : V) := f i = g i ∧ ∃ j ∈ C, G.Adj i j ∧ f j = g j
  have step (i) (hi : i ∈ C) (j) (hj : j ∈ C) (ha : G.Adj i j) (hp : P i) : P j := by
    refine ⟨?_,i,hi,ha.symm,hp.1⟩
    obtain ⟨h₁,k,hk,hik,h₂⟩ := hp
    by_cases hjk : j = k
    · rwa [hjk]
    have hh : G.Adj (g i) (f j) := h₁ ▸ (hf.adj _ hi _ hj).mp ha
    exact (h.either ((hg.mem _).mp hi) ((hg.mem _).mp hj) ((hg.mem _).mp hk)
      ((hg.adj _ hi _ hj).mp ha) ((hg.adj _ hi _ hk).mp hik) (g.injective.ne hjk)
      ((hf.mem _).mp hj) hh).resolve_right (by rw [← h₂]; exact f.injective.ne hjk)
  exact fun i hi => (h.go hx P ⟨h₁,y,hy,he,h₂⟩ step i hi).1

private structure Spin (G : SimpleGraph V) (C : Finset V) (t : V ≃ V) : Prop where
  move : Moves G C G C t
  edge : ∀ i ∈ C, G.Adj i (t i)
  diff : ∀ i ∈ C, t i ≠ t.symm i

private lemma Spin.either (s : Spin G C t) (h : Round G C) (hx : x ∈ C) (hy : y ∈ C)
    (he : G.Adj x y) : y = t x ∨ y = t.symm x :=
  h.either hx ((s.move.mem _).mp hx) ((s.move.inverse.mem _).mp hx) (s.edge _ hx)
    (by simpa using (s.edge _ ((s.move.inverse.mem _).mp hx)).symm) (s.diff _ hx) hy he

private lemma Round.spin [Fintype V] (h : Round G C) (hy : y ∈ C) : ∃ t, Spin G C t := by
  obtain ⟨x,hx,z,hz,hxy,hyz,hne⟩ := h.fork hy
  obtain ⟨t,ht,h₁,h₂⟩ := h.arc hx hy hxy.symm hy hz hyz
  let P (i : V) := G.Adj i (t i) ∧ t i ≠ t.symm i
  have step (i) (hi : i ∈ C) (j) (hj : j ∈ C) (ha : G.Adj i j) (hp : P i) : P j := by
    obtain ⟨had,hdi⟩ := hp
    have hi₁ := (ht.mem _).mp hi
    have hi₂ := (ht.inverse.mem _).mp hi
    have he : G.Adj i (t.symm i) := by
      simpa using ((ht.inverse.adj _ hi _ hi₁).mp had).symm
    rcases h.either hi hi₁ hi₂ had he hdi hj ha with rfl|rfl
    · refine ⟨(ht.adj _ hi _ hi₁).mp had,?_⟩
      rw [t.symm_apply_apply]
      exact fun h' => hdi (t.eq_symm_apply.mpr h')
    · refine ⟨by simpa using he.symm,?_⟩
      rw [t.apply_symm_apply]
      exact fun h' => hdi (t.symm_apply_eq.mp h'.symm).symm
  have base : P y := by
    unfold P
    rw [h₂,← t.eq_symm_apply.mpr h₁]
    exact ⟨hyz,Ne.symm hne⟩
  exact ⟨t,ht,fun _ hi => (h.go hy P base step _ hi).1,fun _ hi => (h.go hy P base step _ hi).2⟩

end

section

open Finset

variable {V : Type} {G : SimpleGraph V} {C : Finset V} {x y : V} {f g t u : V ≃ V}

private def Turns (C : Finset V) (t u f : V ≃ V) := ∀ i ∈ C, f (t i) = u (f i)

private lemma Spin.reverse (s : Spin G C t) : Spin G C t.symm := by
  refine ⟨s.move.inverse,?_,fun i hi => Ne.symm (s.diff i hi)⟩
  intro i hi
  simpa using (s.edge _ ((s.move.inverse.mem _).mp hi)).symm

private lemma Turns.back (s : Spin G C t) (h : Turns C t u f) : Turns C t.symm u.symm f := by
  intro i hi
  exact u.eq_symm_apply.mpr (by simpa using (h _ ((s.move.inverse.mem _).mp hi)).symm)

private lemma Spin.direct (s : Spin G C t) (r : Spin G C u) (h : Round G C)
    (hf : Moves G C G C f) (hx : x ∈ C) (he : f (t x) = u (f x)) : Turns C t u f := by
  have hx' := (s.move.mem _).mp hx
  have h₁ := r.either h ((hf.mem _).mp hx') ((hf.mem _).mp ((s.move.mem _).mp hx'))
    ((hf.adj _ hx' _ ((s.move.mem _).mp hx')).mp (s.edge _ hx'))
  have h₂ : f (t (t x)) = u (f (t x)) := by
    apply h₁.resolve_right
    rw [he,u.symm_apply_apply]
    exact f.injective.ne (fun h => s.diff _ hx (t.eq_symm_apply.mpr h))
  exact h.pin (s.move.thenMove hf) (hf.thenMove r.move) hx hx' (s.edge _ hx) he h₂

private lemma Spin.direction (s : Spin G C t) (h : Round G C) (hf : Moves G C G C f) (hx : x ∈ C) :
    Turns C t t f ∨ Turns C t t.symm f := by
  have hx' := (s.move.mem _).mp hx
  exact (s.either h ((hf.mem _).mp hx) ((hf.mem _).mp hx')
    ((hf.adj _ hx _ hx').mp (s.edge _ hx))).imp
      (s.direct s h hf hx) (s.direct s.reverse h hf hx)

private lemma Spin.unique (s : Spin G C t) (h : Round G C) (hf : Moves G C G C f)
    (hg : Moves G C G C g) (hf' : Turns C t u f) (hg' : Turns C t u g)
    (hx : x ∈ C) (he : f x = g x) : ∀ i ∈ C, f i = g i :=
  h.pin hf hg hx ((s.move.mem _).mp hx) (s.edge _ hx) he (by rw [hf' x hx,hg' x hx,he])

private structure Shift (G : SimpleGraph V) (C : Finset V) (t g : V ≃ V) : Prop where
  move : Moves G C G C g
  forward : Turns C t t g
  same : ∀ f : V ≃ V, Moves G C G C f → Turns C t t f → ∀ i ∈ C, f (g i) = g (f i)
  flip : ∀ f : V ≃ V, Moves G C G C f → Turns C t t.symm f → ∀ i ∈ C, f (g i) = g.symm (f i)

private lemma Shift.next (s : Spin G C t) (h : Shift G C t g) : Shift G C t (g.trans t) := by
  refine ⟨h.move.thenMove s.move,?_,?_,?_⟩
  · intro i hi
    simp only [Equiv.trans_apply,h.forward _ hi]
  · intro f hf he i hi
    simp only [Equiv.trans_apply,he _ ((h.move.mem _).mp hi),h.same f hf he _ hi]
  · intro f hf he i hi
    have hh := h.same t.symm s.move.inverse (by
      intro j _
      simp) (g.symm (f i)) ((h.move.inverse.mem _).mp ((hf.mem _).mp hi))
    apply g.injective
    change g (f (t (g i))) = g (g.symm (t.symm (f i)))
    rw [he _ ((h.move.mem _).mp hi),h.flip f hf he _ hi,g.apply_symm_apply]
    simpa using hh.symm

private lemma Shift.back (s : Spin G C t) (h : Shift G C t g) : Shift G C t (g.trans t.symm) := by
  refine ⟨h.move.thenMove s.move.inverse,?_,?_,?_⟩
  · intro i hi
    simp only [Equiv.trans_apply,h.forward _ hi,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  · intro f hf he i hi
    rw [Equiv.trans_apply,Turns.back s he _ ((h.move.mem _).mp hi),h.same _ hf he _ hi]
    rfl
  · intro f hf he i hi
    have hh := h.same t s.move (fun _ _ => rfl) (g.symm (f i))
      ((h.move.inverse.mem _).mp ((hf.mem _).mp hi))
    apply g.injective
    change g (f (t.symm (g i))) = g (g.symm (t (f i)))
    rw [Turns.back s he _ ((h.move.mem _).mp hi),h.flip _ hf he _ hi,g.apply_symm_apply]
    simpa using hh.symm

private lemma Spin.shift (s : Spin G C t) (h : Round G C) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ g, Shift G C t g ∧ g x = y := by
  apply h.go hx (fun j => ∃ g, Shift G C t g ∧ g x = j) _ _ y hy
  · exact ⟨Equiv.refl _,⟨reflexive _ _,fun _ _ => rfl,fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl⟩,rfl⟩
  rintro i hi j hj he ⟨g,hg,rfl⟩
  rcases s.either h hi hj he with rfl|rfl
  · exact ⟨_,hg.next s,rfl⟩
  exact ⟨_,hg.back s,rfl⟩

private lemma Spin.flip_twice (s : Spin G C t) (h : Round G C) (hf : Moves G C G C f)
    (he : Turns C t t.symm f) (hx : x ∈ C) : f (f x) = x := by
  obtain ⟨g,hg,he'⟩ := s.shift h hx ((hf.mem _).mp hx)
  have e := hg.flip _ hf he x hx
  rw [he',← he',g.symm_apply_apply] at e
  rwa [he'] at e

private lemma Round.swap [Fintype V] (h : Round G C) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ f : V ≃ V, Moves G C G C f ∧ f x = y ∧ f y = x := by
  obtain ⟨t,s⟩ := h.spin hx
  obtain ⟨f,hf,h₁,h₂⟩ := h.arc hx ((s.move.mem _).mp hx) (s.edge _ hx)
    hy ((s.move.inverse.mem _).mp hy) (s.reverse.edge _ hy)
  have hf' := s.direct s.reverse h hf hx (h₂.trans (congrArg t.symm h₁.symm))
  exact ⟨f,hf,h₁,by simpa only [h₁] using s.flip_twice h hf hf' hx⟩

end

/-! ## When a one-site discrepancy excludes rotations -/

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {C D : Finset V}
  {x y z w : V} {f g t u : V ≃ V} {r s : V → T} {a : T}

private def Keeps (C : Finset V) (r s : V → T) (a : T) (f : V ≃ V) :=
  ∀ i ∈ C, r i = a ↔ s (f i) = a

private lemma Keeps.inv (h : Keeps C r s a f) (hf : Moves G C H D f) :
    Keeps D s r a f.symm := by
  intro i hi
  simpa using (h (f.symm i) ((hf.inverse.mem _).mp hi)).symm

private lemma Trade.keeps (h : Trade G C r H D s x y f) (hx : r x ≠ a) (hy : r y ≠ a) :
    Keeps C r s a f := by
  intro i hi
  by_cases he : i = x
  · rw [he,h.2.2.2.2.1]
    exact iff_of_false hx hy
  by_cases he' : i = y
  · rw [he',h.2.2.2.2.2.1]
    exact iff_of_false hy hx
  rw [h.2.2.2.2.2.2 _ hi he he']

private lemma Trade.keepOther (h : Trade G C r H D s x y f) (hy : r y = tip)
    (hz : z ∈ occupied C r) (hne : z ≠ x) : s (f z) = r z :=
  h.2.2.2.2.2.2 _ (occ_sub hz) hne (fun he => (occ_mem.mp hz).2 (he.symm ▸ hy))

private lemma Trade.lost (h : Trade G C r H D s x y f) (hy : r y = tip) : s (f x) = tip :=
  h.2.2.2.2.1.trans hy

private lemma Trade.flip (h : Trade G C r H D s x y f) (he : r x ≠ r y)
    (sr : Spin G C t) (hc : Round G C)
    (hg : Moves G C H D g) (hk : Keeps C r s (r x) g)
    (hu : Moves G C G C u) (hp : Keeps C r r (r x) u)
    (hn : ∃ i ∈ C, u i ≠ i) : Turns C t t.symm u := by
  have hx := h.2.1
  apply (sr.direction hc hu hx).resolve_left
  intro hh
  obtain ⟨v,hv,hv'⟩ := sr.shift hc hx ((hu.mem _).mp hx)
  have hve := sr.unique hc hv.move hu hv.forward hh hx hv'
  have hp' : Keeps C r r (r x) v := by
    intro i hi
    rw [hve _ hi]
    exact hp _ hi
  let l := f.trans g.symm
  have hl : Moves G C G C l := h.1.thenMove hg.inverse
  have hl' (i) (hi : i ∈ C) : s (f i) = r x ↔ r (l i) = r x :=
    hk.inv hg _ ((h.1.mem _).mp hi)
  have h₁ : r (l x) ≠ r x := by
    rw [ne_eq,← hl' _ hx,h.2.2.2.2.1]
    exact Ne.symm he
  have h₂ : r (l (v x)) ≠ r x := by
    rcases sr.direction hc hl hx with hz|hz
    · rw [hv.same l hl hz _ hx,ne_eq,← hp' _ ((hl.mem _).mp hx)]
      exact h₁
    rw [hv.flip l hl hz _ hx,ne_eq,← hp'.inv hv.move _ ((hl.mem _).mp hx)]
    exact h₁
  have hxe : v x = x := by
    by_contra hvx
    apply h₂
    have hvx' : r (v x) = r x := (hp' x hx).mp rfl
    have hne : v x ≠ y := fun e => he (hvx'.symm.trans (congrArg r e))
    rw [← hl' _ ((hv.move.mem _).mp hx),h.2.2.2.2.2.2 _ ((hv.move.mem _).mp hx) hvx hne]
    exact hvx'
  obtain ⟨i,hi,hi'⟩ := hn
  exact hi' (sr.unique hc hu (reflexive G C) hh (fun _ _ => rfl) hx
    (hv'.symm.trans hxe) i hi)

private lemma Trade.two (h : Trade G C r H D s x y f) (he : r x ≠ r y)
    (sr : Spin G C t) (hc : Round G C)
    (hg : Moves G C H D g) (hk : Keeps C r s (r x) g)
    (hu : Moves G C H D u) (hp : Keeps C r s (r x) u)
    (hn : ∃ i ∈ C, u i ≠ g i) : Turns C t t.symm (u.trans g.symm) := by
  apply h.flip he sr hc hg hk (hu.thenMove hg.inverse)
  · exact fun i hi => (hp _ hi).trans (hk.inv hg _ ((hu.mem _).mp hi))
  obtain ⟨i,hi,hi'⟩ := hn
  exact ⟨i,hi,fun e => hi' (g.symm_apply_eq.mp e)⟩

private lemma Trade.unique (h : Trade G C r H D s x y f) (he : r x ≠ r y)
    (sr : Spin G C t) (hc : Round G C)
    (hg : Moves G C H D g) (hk : Keeps C r s (r x) g)
    (hu : Moves G C H D u) (hp : Keeps C r s (r x) u) (hn : ∃ i ∈ C, u i ≠ g i)
    {v : V ≃ V} (hv : Moves G C H D v) (hq : Keeps C r s (r x) v)
    (hm : ∃ i ∈ C, v i ≠ g i) : ∀ i ∈ C, v i = u i := by
  have ha := h.two he sr hc hg hk hu hp hn
  have hb := h.two he sr hc hg hk hv hq hm
  intro i hi
  by_contra hne
  have hd := h.two he sr hc hu hp hv hq ⟨i,hi,hne⟩
  have hi' := ((hv.thenMove hu.inverse).mem _).mp hi
  have hi'' := ((hv.thenMove hg.inverse).mem _).mp hi
  have e := (ha.back sr _ hi').symm.trans
    (congrArg (u.trans g.symm) (hd i hi).symm)
  apply sr.diff _ hi''
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_symm] using
    e.trans (by simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using hb i hi)

private def Free (G : SimpleGraph V) (C : Finset V) (r : V → T)
    (H : SimpleGraph V) (D : Finset V) (s : V → T) :=
  ∀ i ∈ occupied C r, ∃ j f, Trade G C r H D s i j f ∧ r j = tip

private lemma diff_trade (h : Trade G C r H D s x y f) (hy : r y = tip)
    (h' : Trade G C r H D s z w g) (hw : r w = tip)
    (hx : x ∈ occupied C r) (hne : x ≠ z) : f x ≠ g x := by
  intro hh
  have e := h.lost hy
  rw [hh,h'.keepOther hw hx hne] at e
  exact (occ_mem.mp hx).2 e

private lemma Trade.couple (hx : x ∈ occupied C r) (hz : z ∈ occupied C r) (hne : x ≠ z)
    (h : Trade G C r H D s x y f) (hy : r y = tip)
    (h' : Trade G C r H D s z w g) (hw : r w = tip)
    (hs : Free H D s G C r)
    (i : V) (hi : i ∈ occupied C r) (hxi : r x ≠ r i) (hzi : r z ≠ r i)
    (h₀ : Free G C r H D s) (sr : Spin G C t) (hc : Round G C) :
    g x = f y ∧ (∀ j ∈ occupied C r, r j ≠ r i → j = x ∨ j = z) := by
  obtain ⟨l,e,he,hl⟩ := h₀ _ hi
  have hel : r i ≠ r l := by rw [hl]; exact (occ_mem.mp hi).2
  have hp := h.keeps hxi (by rw [hy]; exact Ne.symm (occ_mem.mp hi).2)
  have hq := h'.keeps hzi (by rw [hw]; exact Ne.symm (occ_mem.mp hi).2)
  have hgf : ∃ m ∈ C, g m ≠ f m :=
    ⟨_,occ_sub hx,Ne.symm (diff_trade h hy h' hw hx hne)⟩
  have hrest (j) (hj : j ∈ occupied C r) (hn : r j ≠ r i) : j = x ∨ j = z := by
    by_contra! hne'
    obtain ⟨m,k,hk,hm⟩ := h₀ _ hj
    have ha := hk.keeps hn (by rw [hm]; exact Ne.symm (occ_mem.mp hi).2)
    have heq := he.unique hel sr hc h.1 hp h'.1 hq hgf hk.1 ha
      ⟨j,occ_sub hj,diff_trade hk hm h hy hj hne'.1⟩
    exact diff_trade hk hm h' hw hj hne'.2 (heq _ (occ_sub hj))
  refine ⟨?_,hrest⟩
  have hfz := h.keepOther hy hz hne.symm
  have hfz' : f z ∈ occupied D s := occ_mem.mpr
    ⟨(h.1.mem _).mp (occ_sub hz),by rw [hfz]; exact (occ_mem.mp hz).2⟩
  obtain ⟨m,k,hk,hm⟩ := hs _ hfz'
  have ha := hk.keeps (a := r i) (by rwa [hfz]) (by rw [hm]; exact Ne.symm (occ_mem.mp hi).2)
  have hb : ∃ j ∈ C, k.symm j ≠ f j := by
    refine ⟨z,occ_sub hz,?_⟩
    intro hh
    have ht := hk.lost hm
    rw [← hh,k.apply_symm_apply] at ht
    exact (occ_mem.mp hz).2 ht
  have hh := he.unique hel sr hc h.1 hp h'.1 hq hgf hk.1.inverse (ha.inv hk.1) hb
  have hfy := h.2.2.2.2.2.1
  have hfy' : f y ∈ occupied D s := occ_mem.mpr
    ⟨(h.1.mem _).mp h.2.2.1,by rw [hfy]; exact (occ_mem.mp hx).2⟩
  have hyz : y ≠ z := fun he => (occ_mem.mp hz).2 (he ▸ hy)
  have hmk := (hk.keepOther hm hfy' (f.injective.ne hyz)).trans hfy
  have ho : k (f y) ∈ occupied C r := occ_mem.mpr
    ⟨(hk.1.mem _).mp (occ_sub hfy'),by rw [hmk]; exact (occ_mem.mp hx).2⟩
  have hnk : k (f y) ≠ z := by
    intro hn
    have hng : g z = f y := (hh z (occ_sub hz)).symm.trans (k.symm_apply_eq.mpr hn.symm)
    have hlost := h'.lost hw
    rw [hng,hfy] at hlost
    exact (occ_mem.mp hx).2 hlost
  have hxe := (hrest _ ho (by rwa [hmk])).resolve_right hnk
  exact (hh _ (occ_sub hx)).symm.trans (k.symm_apply_eq.mpr hxe.symm)

end

/-! ## Eliminating different nontrivial branch types on a cycle -/

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {C D : Finset V}
  {x y z w : V} {f g t u : V ≃ V} {r s : V → T} {a : T}

private lemma Trade.front (hx : x ∈ occupied C r) (hz : z ∈ occupied C r) (hne : x ≠ z)
    (h : Trade G C r H D s x y f) (hy : r y = tip)
    (h' : Trade G C r H D s z w g) (hw : r w = tip)
    (i : V) (hi : i ∈ occupied C r) (hxi : r x ≠ r i) (hzi : r z ≠ r i)
    (h₀ : Free G C r H D s) (sr : Spin G C t) (hc : Round G C)
    (h₁ : g x = f y)
    (hu : Moves G C H D u) (hu₁ : u x = f y) (hu₂ : u z = f z) : False := by
  obtain ⟨l,e,he,hl⟩ := h₀ _ hi
  have hel : r i ≠ r l := by rw [hl]; exact (occ_mem.mp hi).2
  have hp := h.keeps hxi (by rw [hy]; exact Ne.symm (occ_mem.mp hi).2)
  have hq := h'.keeps hzi (by rw [hw]; exact Ne.symm (occ_mem.mp hi).2)
  have ha := he.two hel sr hc h.1 hp h'.1 hq
    ⟨_,occ_sub hx,Ne.symm (diff_trade h hy h' hw hx hne)⟩
  have hb := hu.thenMove h.1.inverse
  have he' : (u.trans f.symm) z = z := f.symm_apply_eq.mpr hu₂
  have hh : Turns C t t.symm (u.trans f.symm) := by
    apply (sr.direction hc hb (occ_sub hx)).resolve_left
    intro hk
    have heq := sr.unique hc hb (reflexive _ _) hk (fun _ _ => rfl) (occ_sub hz)
      he' x (occ_sub hx)
    exact h.2.2.2.1 (f.injective ((f.symm_apply_eq.mp heq).symm.trans hu₁))
  have heq := sr.unique hc (h'.1.thenMove h.1.inverse) hb ha hh (occ_sub hx)
    (congrArg f.symm (h₁.trans hu₁.symm)) _ (occ_sub hz)
  exact diff_trade h' hw h hy hz hne.symm ((f.symm.injective heq).trans hu₂)

private lemma Trade.spot (h : Trade G C r H D s x y f) (hy : r y = tip)
    (hr : ∀ j ∈ occupied C r, r j ≠ a → j = x ∨ j = z)
    (j : V) (hj : j ∈ D) (hn : s j ≠ tip) (hna : s j ≠ a) : j = f y ∨ j = f z := by
  obtain ⟨k,rfl⟩ := f.surjective j
  by_cases hk : k = y
  · exact .inl (congrArg f hk)
  have hkx : k ≠ x := fun e => hn (e.symm ▸ h.lost hy)
  rw [h.2.2.2.2.2.2 k ((h.1.mem _).mpr hj) hkx hk] at hn hna
  exact .inr (congrArg f ((hr _ (occ_mem.mpr ⟨(h.1.mem _).mpr hj,hn⟩) hna).resolve_left hkx))

private lemma Free.bound [Fintype V] (h₀ : Free G C r H D s) (hs : Free H D s G C r)
    (hc : Round G C) (i : V) (hi : i ∈ occupied C r)
    (hx : x ∈ occupied C r) (hz : z ∈ occupied C r)
    (hxi : r x ≠ r i) (hzi : r z ≠ r i) : x = z := by
  by_contra hne
  obtain ⟨y,f,h,hy⟩ := h₀ _ hx
  obtain ⟨w,g,h',hw⟩ := h₀ _ hz
  obtain ⟨t,sr⟩ := hc.spin (occ_sub hi)
  obtain ⟨h₁,hr⟩ := Trade.couple hx hz hne h hy h' hw hs i hi hxi hzi h₀ sr hc
  obtain ⟨l,e,he,hl⟩ := h₀ _ hi
  have hxe := he.keepOther hl hx (fun eq => hxi (congrArg r eq))
  have hze := he.keepOther hl hz (fun eq => hzi (congrArg r eq))
  have ha := h.spot hy hr _ ((he.1.mem _).mp (occ_sub hx))
    (by rw [hxe]; exact (occ_mem.mp hx).2) (by rwa [hxe])
  have hb := h.spot hy hr _ ((he.1.mem _).mp (occ_sub hz))
    (by rw [hze]; exact (occ_mem.mp hz).2) (by rwa [hze])
  rcases ha with ha|ha
  · apply Trade.front hx hz hne h hy h' hw i hi hxi hzi h₀ sr hc h₁ he.1 ha
    exact hb.resolve_left (fun h => hne (e.injective (ha.trans h.symm)))
  have hb := hb.resolve_right (fun h => hne (e.injective (ha.trans h.symm)))
  obtain ⟨b,hb',hbx,hbz⟩ := hc.swap (occ_sub hx) (occ_sub hz)
  exact Trade.front hx hz hne h hy h' hw i hi hxi hzi h₀ sr hc h₁ (hb'.thenMove he.1)
    (by simp [hbx,hb]) (by simp [hbz,ha])

private lemma Trade.align_swap (h : Trade G C r H D s x y f)
    (hg : Moves G C G C g) (hx : g x = y) (hy : g y = x)
    (hrest : ∀ i ∈ C, i ≠ x → i ≠ y → r (g i) = r i) : Align G C r H D s := by
  refine ⟨g.trans f,hg.thenMove h.1,?_⟩
  intro i hi
  rw [Equiv.trans_apply]
  by_cases hix : i = x
  · rw [hix,hx,h.2.2.2.2.2.1]
  by_cases hiy : i = y
  · rw [hiy,hy,h.2.2.2.2.1]
  rw [h.2.2.2.2.2.2 _ ((hg.mem _).mp hi) (by rw [← hy]; exact g.injective.ne hiy)
    (by rw [← hx]; exact g.injective.ne hix),hrest i hi hix hiy]

private theorem Free.plain [Fintype V] (h₀ : Free G C r H D s) (hs : Free H D s G C r)
    (hc : Round G C) (he : Exchange G C r H D s) (hno : ¬ Align G C r H D s)
    (hv : ∃ i ∈ C, r i = up tip) : ∀ x ∈ C, r x = tip ∨ r x = up tip := by
  obtain ⟨i,hi,hi'⟩ := hv
  have hi₀ : i ∈ occupied C r := occ_mem.mpr ⟨hi,by rw [hi']; simp⟩
  intro x hx
  by_contra! hn
  have hx' := occ_mem.mpr ⟨hx,hn.1⟩
  have hxi : r x ≠ r i := by rw [hi']; exact hn.2
  have only (j) (hj : j ∈ C) (hjx : j ≠ x) (hji : j ≠ i) : r j = tip := by
    by_contra hk
    have hj' := occ_mem.mpr ⟨hj,hk⟩
    by_cases h : r j = r i
    · exact hji (h₀.bound hs hc x hx' hj' hi₀ (by rw [h]; exact Ne.symm hxi) (Ne.symm hxi))
    exact hjx (h₀.bound hs hc i hi₀ hj' hx' h hxi)
  obtain ⟨a,ht⟩ := exists_trim hn.1
  obtain ⟨y,hy,hne,hya,f,hf,h₁,h₂,h₃⟩ := he _ hx _ ht
  have hyi : y = i := by
    by_contra hyi
    have ha := (only _ hy hne hyi).symm.trans hya
    have hm := ht.order
    rw [← ha,mass_tip] at hm
    exact hn.2 (mass_two hm)
  subst y
  obtain ⟨g,hg,hgx,hgi⟩ := hc.swap hx hi
  apply hno
  apply Trade.align_swap (x := x) (y := i) (f := f)
    ⟨hf,hx,hi,Ne.symm hne,h₁,h₂,h₃⟩ hg hgx hgi
  intro j hj hjx hji
  rw [only j hj hjx hji,only (g j) ((hg.mem _).mp hj)
    (by rw [← hgi]; exact g.injective.ne hji) (by rw [← hgx]; exact g.injective.ne hjx)]

end

/-! ## Gaps between single-leaf attachments -/

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {S A B C D : Finset V}
  {p q : V → V} {r s : V → T} {x y v : V} {f σ : V ≃ V}

private lemma Crown.alone (g : Crown G univ C p r) (hv : v ∉ C) : r (p v) ≠ tip := by
  intro ht
  have hh := g.fits _ (g.proj _ (mem_univ v))
  rw [ht] at hh
  have he : v ∈ cell univ p (p v) := in_cell.mpr ⟨mem_univ _,rfl⟩
  rw [hh.single,mem_singleton] at he
  exact hv (he.symm ▸ g.proj _ (mem_univ _))

private lemma Crown.pair (g : Crown G univ C p r) (hx : x ∈ C) (ht : r x = up tip) :
    ∃ v ∉ C, p v = x ∧ LeafAt G v x ∧ cell univ p x = {x,v} := by
  obtain ⟨v,_,hdeg,hv⟩ := g.has_leaf hx (by rw [ht]; simp)
  have hne : v ∉ C := fun h => by have := g.core_deg h; omega
  have hxv : x ≠ v := fun e => hne (e ▸ hx)
  have he : cell univ p x = {x,v} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (g.fits _ hx).mem
        (singleton_subset_iff.mpr (in_cell.mpr ⟨mem_univ _,hv⟩))
    rw [(g.fits _ hx).card,ht,mass_up,mass_tip,card_pair hxv]
  obtain ⟨z,hz⟩ := exists_parent (show (G.neighborSet v).ncard = 1 by rwa [← nbr_all])
  have hm : z ∈ cell univ p x := in_cell.mpr ⟨mem_univ _,
    (g.locality (mem_univ _) hne (mem_univ _) hz.edge).trans hv⟩
  rw [he,mem_insert,mem_singleton] at hm
  have hzx := hm.resolve_right (Ne.symm hz.ne)
  subst z
  exact ⟨v,hne,hv,hz,he⟩

private lemma Crown.single_core (g : Crown G univ C p r) (hx : Solo C r x) (ht : r x = up tip) :
    ∃ v, C = univ.erase v ∧ LeafAt G v x := by
  obtain ⟨v,hv,_,h,hcell⟩ := g.pair hx.mem ht
  refine ⟨v,?_,h⟩
  ext i
  simp only [mem_erase,mem_univ,and_true]
  refine ⟨fun hi e => hv (e ▸ hi),fun hne => ?_⟩
  by_contra hi
  have hp : p i = x := by
    by_contra hp
    exact g.alone hi (hx.only _ (g.proj _ (mem_univ _)) hp)
  have hh : i ∈ cell univ p x := in_cell.mpr ⟨mem_univ _,hp⟩
  rw [hcell,mem_insert,mem_singleton] at hh
  exact hi ((hh.resolve_right hne).symm ▸ hx.mem)

private def Plain (C : Finset V) (r : V → T) := ∀ i ∈ C, r i = tip ∨ r i = up tip

private lemma Crown.hair (g : Crown G univ C p r) (h : Plain C r) (hv : v ∉ C) :
    LeafAt G v (p v) := by
  have hp := g.proj v (mem_univ _)
  obtain ⟨i,_,_,hi,hcell⟩ := g.pair hp ((h _ hp).resolve_left (g.alone hv))
  have hh : v ∈ cell univ p (p v) := in_cell.mpr ⟨mem_univ _,rfl⟩
  rw [hcell,mem_insert,mem_singleton] at hh
  have e := hh.resolve_left (fun e => hv (e.symm ▸ hp))
  subst i
  exact hi

private lemma Crown.support (g : Crown G univ C p r) (h : Plain C r) (hx : x ∈ C) :
    r x = up tip ↔ ∃ v ∉ C, G.Adj v x := by
  constructor
  · intro ht
    obtain ⟨v,hv,_,he,_⟩ := g.pair hx ht
    exact ⟨v,hv,he.edge⟩
  rintro ⟨v,hv,he⟩
  have h' := (g.hair h hv x).mp he
  exact (h x hx).resolve_left (by rw [h']; exact g.alone hv)

private lemma Crown.bounds (g : Crown G univ C p r) (hc : Round G C) (ht : Plain C r)
    (hb : Piece G B (select C r (· = tip))) {a : T} (hfit : Fits G B x a) (hm : Many C r) :
    ∀ i ∈ C \ B, 2 ≤ (nbr G (univ \ B) i).card := by
  have hs : B ⊆ C := fun _ hi => (selected.mp (hb.1 hi)).1
  have hain : C \ B ⊆ univ \ B := sdiff_subset_sdiff (subset_univ _) (Finset.Subset.refl _)
  intro i hi
  obtain ⟨hi,hne⟩ := mem_sdiff.mp hi
  by_cases he : r i = tip
  · have hle : nbr G C i ⊆ nbr G (univ \ B) i := by
      intro j hj
      obtain ⟨_,ha⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hj =>
        hne (hb.2 _ hj _ (selected.mpr ⟨hi,he⟩) ha.symm)⟩,ha⟩
    exact (g.thick _ hi).trans (card_le_card hle)
  obtain ⟨v,hv,ha⟩ := (g.support ht hi).mp ((ht _ hi).resolve_left he)
  obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := hm
  have nx : x ∉ B := fun h => hx' (selected.mp (hb.1 h)).2
  have ny : y ∉ B := fun h => hy' (selected.mp (hb.1 h)).2
  obtain ⟨u,hu,hui,hu'⟩ : ∃ u ∈ C, u ≠ i ∧ u ∉ B := by
    by_cases h : x = i
    · exact ⟨_,hy,by rw [← h]; exact Ne.symm hxy,ny⟩
    exact ⟨_,hx,h,nx⟩
  have hk : ∃ j ∈ C \ B, G.Adj i j := by
    by_contra! hn
    have hl : B ⊆ C.erase u :=
      fun j hj => mem_erase.mpr ⟨fun e => hu' (e ▸ hj),hs hj⟩
    have hle := hc.step (erase_ssubset hu) hl hfit (mem_erase.mpr ⟨Ne.symm hui,hi⟩) hne
    have he' : nbr G C i ⊆ nbr G B i := by
      intro j hj
      obtain ⟨hj,he'⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨Classical.byContradiction
        (fun h => hn _ (mem_sdiff.mpr ⟨hj,h⟩) he'),he'⟩
    have := (g.thick i hi).trans ((card_le_card he').trans hle)
    omega
  obtain ⟨j,hj,hij⟩ := hk
  have hne' : v ≠ j := fun e => hv (e.symm ▸ (mem_sdiff.mp hj).1)
  have hle : ({v,j} : Finset V) ⊆ nbr G (univ \ B) i :=
    insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h => hv (hs h)⟩,ha.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hain hj,hij⟩))
  exact (card_pair hne').symm.le.trans (card_le_card hle)

omit [Fintype V] in
private lemma CopyPart.image (h : CopyPart G S H f) : Moves G S H (S.image f) f :=
  ⟨fun i => by simp,h⟩

private lemma CopyPart.sites (h : CopyPart G S H f) (g : Crown H univ D q s)
    (het : Plain D s) (he : C.card = D.card) (hr : Retains S D f)
    (hb : ∀ i ∈ C, i ∈ S → 2 ≤ (nbr G S i).card) :
    ∀ i, i ∈ C ↔ f i ∈ D := by
  have hs : C ⊆ pull f D := by
    intro i hi
    by_cases h₁ : i ∈ S
    swap
    · exact (mem_union.mp (show i ∈ S ∪ pull f D by rw [hr]; exact mem_univ _)).resolve_left h₁
    rw [mem_pull]
    by_contra hn
    have hle := (hb i hi h₁).trans ((h.image.degree h₁).le.trans
      (card_le_card (nbr_le _ _ (subset_univ _))))
    rw [nbr_all,(g.hair het hn).deg] at hle
    omega
  have hh : C = pull f D :=
    eq_of_subset_of_card_le hs (by rw [pull,card_image_of_injective _ f.symm.injective,he])
  exact fun i => by rw [← mem_pull,← hh]

private lemma CopyPart.paint (h : CopyPart G S H f) (g : Crown G univ C p r) (k : Crown H univ D q s)
    (ht : Plain C r) (ht' : Plain D s)
    (hm : ∀ i, i ∈ C ↔ f i ∈ D) (ha : ∀ i ∉ C, i ∈ S)
    (hb : ∀ i ∈ occupied C r, i ∈ S) :
    ∀ i ∈ C, r i = s (f i) := by
  have h₁ (v : V) (hv : v ∉ C) : q (f v) = f (p v) := by
    have hi := hb _ (occ_mem.mpr ⟨g.proj _ (mem_univ _),g.alone hv⟩)
    exact ((k.hair ht' (mt (hm _).mpr hv) (f (p v))).mp
      ((h _ (ha _ hv) _ hi).mp (g.hair ht hv).edge)).symm
  intro i hi
  have hi' := (hm _).mp hi
  have he : r i = up tip ↔ s (f i) = up tip := by
    rw [g.support ht hi,k.support ht' hi']
    constructor
    · rintro ⟨v,hv,hh⟩
      have hp := (g.hair ht hv _).mp hh
      exact ⟨_,mt (hm _).mpr hv,(k.hair ht' (mt (hm _).mpr hv) _).mpr (by rw [h₁ _ hv,hp])⟩
    rintro ⟨w,hw,hh⟩
    obtain ⟨v,rfl⟩ := f.surjective w
    have hv := mt (hm _).mp hw
    have he' := (k.hair ht' hw _).mp hh
    rw [h₁ _ hv] at he'
    exact ⟨_,hv,(g.hair ht hv _).mpr (f.injective he')⟩
  rcases ht i hi with h|h
  · have hn : s (f i) ≠ up tip := fun he' => up_ne tip ((he.mpr he').symm.trans h)
    exact h.trans ((ht' _ hi').resolve_right hn).symm
  exact h.trans (he.mp h).symm

private lemma Round.complete (hc : Round G C) (hd : Round H D) (h₀ : Moves G C H D σ)
    (hs : A ⊆ C) (ht : A ≠ C) {a : T} (hp : Fits G A x a)
    (hf : Moves G A H (A.image f) f)
    (hm : ∀ i, i ∈ C ↔ f i ∈ D) (he : ∀ i ∈ C, r i = s (f i))
    (hn : ∀ i ∈ C \ A, r i = tip) : Align G C r H D s := by
  obtain ⟨j,hj,v,hv,ha,hv'⟩ : ∃ j ∈ A, ∃ v ∈ C, G.Adj j v ∧ v ∉ A := by
    by_contra! h
    exact ht (Finset.Subset.antisymm hs (hc.reach _ hs ⟨_,hp.mem⟩ h))
  have hB : A.image f ⊆ D := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact (hm _).mp (hs hu)
  have hnbr : (nbr G A j).card < 2 := by
    rw [← hc.two _ (hs hj)]
    exact card_lt_card ⟨nbr_le _ _ hs,fun h => hv' (mem_filter.mp (h
      (mem_filter.mpr ⟨hv,ha⟩))).1⟩
  rw [hf.degree hj] at hnbr
  have hh := hd.split_degree hB ((hm _).mp (hs hj))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nbr H (D \ A.image f) (f j)).card by omega)
  obtain ⟨hw,ha'⟩ := mem_filter.mp hw
  obtain ⟨_,hp'⟩ := hp.reroot hj
  obtain ⟨e,het,he',_,he''⟩ := hc.extend hd h₀ hs hB hp' hf (mem_sdiff.mpr ⟨hv,hv'⟩) ha hw ha'
  refine ⟨e,het,?_⟩
  intro i hi
  by_cases hi' : i ∈ A
  · rw [he' _ hi',← he i hi]
  have hv := mem_sdiff.mpr ⟨hi,hi'⟩
  obtain ⟨hd',ha'⟩ := mem_sdiff.mp ((he''.mem _).mp hv)
  obtain ⟨u,hu⟩ := f.surjective (e i)
  have hu' := (hm _).mpr (hu.symm ▸ hd')
  have hua : u ∉ A := fun hh => ha' (mem_image.mpr ⟨u,hh,hu⟩)
  rw [hn _ hv,← hu,← he _ hu',hn _ (mem_sdiff.mpr ⟨hu',hua⟩)]

private lemma MatchDeck.gap (h : MatchDeck G H σ) (g : Crown G univ C p r) (k : Crown H univ D q s)
    (hc : Round G C) (hd : Round H D) (ht : Plain C r) (ht' : Plain D s)
    (hm : Many C r) (h₀ : Moves G C H D f) (hb : ∃ i ∈ C, r i = tip) :
    Align G C r H D s := by
  obtain ⟨v,hv,hv'⟩ := hb
  obtain ⟨x,hx,_,_,_,hx',_⟩ := id hm
  have h₁ : select C r (· = tip) ⊂ C :=
    ⟨fun _ hi => (selected.mp hi).1,fun hh => hx' (selected.mp (hh hx)).2⟩
  obtain ⟨B,_,hp,hB⟩ := hc.piece h₁ (selected.mpr ⟨hv,hv'⟩)
  have hs := hp.1.trans h₁.1
  have hocc (j) (hj : j ∈ occupied C r) : j ∉ B := fun h =>
    (occ_mem.mp hj).2 (selected.mp (hp.1 h)).2
  have h₂ := hocc _ (occ_mem.mpr ⟨hx,hx'⟩)
  have hs' : B ⊂ C := ⟨hs,fun h => h₂ (h hx)⟩
  obtain ⟨a,hA⟩ := hc.other hs' hB (mem_sdiff.mpr ⟨hx,h₂⟩)
  have he : C.card = D.card := by rw [← h₀.image,card_image_of_injective _ f.injective]
  have hs₀ : univ \ B ≠ univ := by
    intro hh
    exact (mem_sdiff.mp (show v ∈ univ \ B by rw [hh]; exact mem_univ _)).2 hB.mem
  have hs₁ : univ \ B ∪ C = univ := by
    ext i
    by_cases hi : i ∈ B
    · simp [hs hi]
    simp [hi]
  obtain ⟨e,he',hr⟩ := h.retain_copy g k he hs₀ hs₁
  have hf := he'.sites k ht' he hr (fun _ hi hi' =>
    g.bounds hc ht hp hB hm _ (mem_sdiff.mpr ⟨hi,(mem_sdiff.mp hi').2⟩))
  have hv := he'.paint g k ht ht' hf
    (fun i hi => mem_sdiff.mpr ⟨mem_univ _,mt (@hs i) hi⟩)
    (fun i hi => mem_sdiff.mpr ⟨mem_univ _,hocc _ hi⟩)
  have hsub : C \ B ⊆ univ \ B := sdiff_subset_sdiff (subset_univ _) (Finset.Subset.refl _)
  have hk : CopyPart G (C \ B) H e := fun _ hi _ hj => he' _ (hsub hi) _ (hsub hj)
  refine hc.complete hd h₀ sdiff_subset ?_ hA hk.image hf hv ?_
  · intro hh
    exact (mem_sdiff.mp (show v ∈ C \ B by rw [hh]; exact hs hB.mem)).2 hB.mem
  rw [Finset.sdiff_sdiff_eq_self hs]
  exact fun _ hi => (selected.mp (hp.1 hi)).2

omit [Fintype V] in
private lemma Align.back (h : Align G C r H D s) : Align H D s G C r := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f.symm,hf.inverse,?_⟩
  intro i hi
  simpa using (he _ ((hf.inverse.mem _).mp hi)).symm

private theorem MatchDeck.round (h : MatchDeck G H σ)
    (g : Crown G univ C p r) (k : Crown H univ D q s)
    (hc : Round G C) (hh : H.Connected)
    (he : labels C r = labels D s) (hv : ∃ i ∈ C, r i = up tip) :
    Nonempty (G ≃g H) := by
  by_contra hn
  have hno : ¬ Align G C r H D s := fun ha => hn (ha.iso g k)
  have h₁ : Free G C r H D s := fun _ hi => h.single g k he hno hi
  have h₂ : Free H D s G C r := fun _ hi =>
    h.symm.single k g he.symm (fun ha => hno ha.back) hi
  have ht := h₁.plain h₂ hc (exchange_of_diff (h.lowers g k) he hno) hno hv
  have ht' : Plain D s := by
    intro i hi
    have hx : s i ∈ labels C r := he.symm ▸ (mem_labels.mpr ⟨i,hi,rfl⟩ : s i ∈ labels D s)
    obtain ⟨j,hj,hj'⟩ := mem_labels.mp hx
    rw [← hj']
    exact ht _ hj
  obtain ⟨x,hx,hx'⟩ := hv
  obtain ⟨y,f,ht₀,hy⟩ := h₁ x (occ_mem.mpr ⟨hx,by rw [hx']; simp⟩)
  have hd := k.round hh (by
    intro i hi
    obtain ⟨j,rfl⟩ := f.surjective i
    have hj := (ht₀.1.mem _).mpr hi
    rw [← ht₀.1.degree hj,hc.two _ hj])
  apply hno
  by_cases hm : Many C r
  · exact h.gap g k hc hd ht ht' hm ht₀.1 ⟨_,ht₀.2.2.1,hy⟩
  have hs := solo_of_not_many hm hx (by rw [hx']; simp)
  obtain ⟨u,hu,hu₁,hu₂⟩ := hc.swap hx ht₀.2.2.1
  apply ht₀.align_swap hu hu₁ hu₂
  intro i hi hix hiy
  rw [hs.only _ hi hix,hs.only _ ((hu.mem _).mp hi) (by rw [← hu₂]; exact u.injective.ne hiy)]

end

/-! ## Translating label counts into restrictions on core automorphisms -/

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {C D N : Finset V}
  {p q : V → V} {r s : V → T} {x y : V} {f g σ : V ≃ V} {a : T}

private lemma coreCount_same (hf : Moves G C H D f) : coreCount G C G C = coreCount G C H D := by
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun e => e.trans f, fun e => e.trans f.symm, by intro e; ext; simp, by intro e; ext; simp⟩
  apply tally_equiv E
  intro g
  constructor
  · exact fun h => h.thenMove hf
  intro h
  change Moves G C H D (g.trans f) at h
  have he : (g.trans f).trans f.symm = g := by ext; simp
  rw [← he]
  exact h.thenMove hf.inverse

omit [Fintype V] in
private lemma Trade.site (h : Trade G C r H D s x y f) (hy : r y = tip) (hx : r x ≠ tip)
    (h₁ : Lowers G C r H D s) (h₂ : Lowers H D s G C r) (hm : Many C r) (hn : Many D s) :
    Site G C x y := by
  have hp := respects_site h.1 x
  have hw := le_antisymm (h₁.weight_le h₂ hp hm) (h₂.weight_le h₁ hp.rev hn)
  by_contra hne
  have hr : Site G C x x := ⟨Equiv.refl _,reflexive _ _,rfl⟩
  have e : weight D (Site H D (f x)) s =
      ∑ i ∈ C, if Site G C x i then mass (s (f i)) else 0 :=
    (Finset.sum_equiv f h.1.mem (fun i hi => by simp only [hp f h.1 _ hi])).symm
  rw [e] at hw
  apply hw.symm.not_lt
  unfold weight
  apply Finset.sum_lt_sum
  · intro i hi
    by_cases hix : i = x
    · rw [hix,h.lost hy,if_pos hr,if_pos hr,mass_tip]
      exact mass_pos (r x)
    by_cases hiy : i = y
    · simp [hiy,hne]
    rw [h.2.2.2.2.2.2 _ hi hix hiy]
  refine ⟨x,h.2.1,?_⟩
  rw [h.lost hy,if_pos hr,if_pos hr,mass_tip]
  exact mass_gt hx

omit [Fintype V] in
private lemma Trade.obstruct (h : Trade G C r H D s x y f) (hy : r y = tip) (hno : ¬ Align G C r H D s)
    (hu : Moves G C G C g) (hx : g x = y) :
    ∃ i ∈ occupied C r, i ≠ x ∧ g i ≠ i := by
  by_contra! ht
  have hrest (i : V) (hi : i ∈ C) (hix : i ≠ x) (hiy : i ≠ y) : s (f i) = r i :=
    h.2.2.2.2.2.2 _ hi hix hiy
  have hblank (hy : r y = tip) : Align G C r H D s := by
    refine ⟨g.trans f,hu.thenMove h.1,?_⟩
    intro i hi
    rw [Equiv.trans_apply]
    by_cases he : i = x
    · rw [he,hx,h.2.2.2.2.2.1]
    have hg : g i ≠ y := by rw [← hx]; exact g.injective.ne he
    by_cases ha : r i = tip
    · rw [ha]
      by_cases hb : g i = x
      · rw [hb,h.lost hy]
      rw [hrest _ ((hu.mem _).mp hi) hb hg]
      symm
      by_contra hh
      have e := g.injective (ht _ (occ_mem.mpr ⟨(hu.mem _).mp hi,hh⟩) hb)
      exact hh (e.symm ▸ ha)
    rw [ht i (occ_mem.mpr ⟨hi,ha⟩) he,hrest i hi he (fun e => ha (e.symm ▸ hy))]
  exact hno (hblank hy)

end

/-! ## Neighbor degrees and recognition of newly created leaves -/

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {f σ : V ≃ V}
  {x y u v w : V}

private lemma unmark (h : Moves G (univ.erase u) H (univ.erase v) f) : f u = v := by
  have := h.mem u
  simpa using this

private def ringCount (G : SimpleGraph V) (v : V) (d : ℕ) :=
  ((nbr G univ v).filter fun i => (G.neighborSet i).ncard = d + 1).card

private lemma card_distribution (G : SimpleGraph V) (v : V) (d : ℕ) :
    (univ.filter (fun i => d < (G.neighborSet i).ncard)).card =
      ((univ.erase v).filter (fun i => d < (nbr G (univ.erase v) i).card)).card +
      ringCount G v d + (if d < (G.neighborSet v).ncard then 1 else 0) := by
  have he : nbr G univ v = (univ.erase v).filter (G.Adj v) := by
    ext i
    by_cases hi : i = v
    · simp [nbr,hi]
    simp [nbr,hi]
  rw [Finset.card_filter,Finset.card_filter,ringCount,Finset.card_filter,he,sum_filter,
    ← Finset.sum_erase_add _ _ (mem_univ v),← sum_add_distrib]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro i _
  have h := degree_out G i v
  rw [G.adj_comm] at h
  split_ifs at * <;> omega

private lemma MatchDeck.ringCount (h : MatchDeck G H σ) (v : V) (d : ℕ) :
    LeafRec.ringCount G v d = LeafRec.ringCount H (σ v) d := by
  obtain ⟨f,hf⟩ := h.moves v
  have e : (univ.filter (fun i => d < (G.neighborSet i).ncard)).card =
      (univ.filter (fun i => d < (H.neighborSet i).ncard)).card :=
    Finset.card_equiv σ (by intro i; simp [h.1])
  have he : ((univ.erase v).filter (fun i => d < (nbr G (univ.erase v) i).card)).card =
      ((univ.erase (σ v)).filter (fun i => d < (nbr H (univ.erase (σ v)) i).card)).card := by
    apply Finset.card_equiv f
    intro i
    rw [mem_filter,mem_filter]
    rw [← hf.mem]
    exact and_congr_right fun hi => by rw [hf.degree hi]
  rw [card_distribution G v d,card_distribution H (σ v) d,he,h.1] at e
  omega

private lemma MatchDeck.neighbor {i : V} (h : MatchDeck G H σ) (ha : G.Adj v i)
    {d : ℕ} (he : (G.neighborSet i).ncard = d + 1) :
    ∃ j, H.Adj (σ v) j ∧ (H.neighborSet j).ncard = d + 1 := by
  have hh : 0 < LeafRec.ringCount G v d := card_pos.mpr ⟨i,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,he⟩⟩
  rw [h.ringCount] at hh
  obtain ⟨j,hj⟩ := card_pos.mp hh
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact ⟨_,(mem_filter.mp hj).2,he⟩

private lemma MatchDeck.all_two (h : MatchDeck G H σ) (hv : ∀ i, G.Adj v i →
    (G.neighborSet i).ncard = 2) : ∀ j, H.Adj (σ v) j → (H.neighborSet j).ncard = 2 := by
  have hh : LeafRec.ringCount G v 1 = (G.neighborSet v).ncard := by
    unfold LeafRec.ringCount
    have ht : ((nbr G univ v).filter fun i => (G.neighborSet i).ncard = 1 + 1) = nbr G univ v :=
      filter_true_of_mem (by intro i hi; exact hv i (mem_filter.mp hi).2)
    rw [ht,nbr_all]
  rw [h.ringCount,h.1,← nbr_all] at hh
  have he := eq_of_subset_of_card_le (filter_subset (fun i =>
    (H.neighborSet i).ncard = 1 + 1) (nbr H univ (σ v))) hh.ge
  intro j hj
  have hhj : j ∈ nbr H univ (σ v) := mem_filter.mpr ⟨mem_univ _,hj⟩
  rw [← he] at hhj
  exact (mem_filter.mp hhj).2

private def NearLeaf (G : SimpleGraph V) (d : ℕ) :=
  ∃ a b, G.Adj a b ∧ (G.neighborSet a).ncard = 1 ∧ (G.neighborSet b).ncard = d

private lemma MatchDeck.near (h : MatchDeck G H σ) {d : ℕ} (hp : NearLeaf G d) : NearLeaf H d := by
  obtain ⟨a,b,ha,hb,he⟩ := hp
  have hd : 0 < (G.neighborSet b).ncard :=
    Set.ncard_pos (Set.toFinite _) |>.mpr ⟨a,ha.symm⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨j,hj,hj'⟩ := h.neighbor ha hk
  exact ⟨_,_,hj,(h.1 _).symm.trans hb,hj'.trans (hk.symm.trans he)⟩

private def GoodCut (G : SimpleGraph V) (v : V) :=
  (∀ i, G.Adj v i → (G.neighborSet i).ncard = 2) ∧
  ∀ i, G.Adj v i → ∃ j, G.Adj i j ∧ j ≠ v ∧ ¬ G.Adj v j ∧
    2 ≤ (G.neighborSet j).ncard ∧ ¬ NearLeaf G (G.neighborSet j).ncard

private theorem MatchDeck.restore (h : MatchDeck G H σ) (hv : GoodCut G v) :
    Nonempty (G ≃g H) := by
  obtain ⟨f,hf⟩ := h.moves v
  have he := unmark hf
  have ht := h.all_two hv.1
  have hp (i) (hi : G.Adj v i) : H.Adj (f v) (f i) := by
    rw [he]
    by_contra hn
    obtain ⟨j,hij,hj,hvj,h₂,h₃⟩ := hv.2 _ hi
    have hi' := mem_erase.mpr ⟨hi.ne',mem_univ _⟩
    have hj' := mem_erase.mpr ⟨hj,mem_univ _⟩
    have hx : (H.neighborSet (f i)).ncard = 1 := by
      have h₀ := degree_out G i v
      have h₁ := degree_out H (f i) (σ v)
      rw [hf.degree hi',if_pos hi.symm,hv.1 _ hi] at h₀
      rw [if_neg (mt SimpleGraph.Adj.symm hn)] at h₁
      omega
    have hy : (H.neighborSet (f j)).ncard = (G.neighborSet j).ncard := by
      have h₀ := degree_out G j v
      have h₁ := degree_out H (f j) (σ v)
      rw [hf.degree hj',if_neg (mt SimpleGraph.Adj.symm hvj)] at h₀
      by_cases ha : H.Adj (σ v) (f j)
      · rw [if_pos ha.symm,ht _ ha] at h₁
        omega
      rw [if_neg (mt SimpleGraph.Adj.symm ha)] at h₁
      omega
    exact h₃ (h.symm.near ⟨_,_,(hf.adj _ hi' _ hj').mp hij,hx,hy⟩)
  apply h.iso_of_edges f
  intro i j hij
  by_cases hi : i = v
  · subst i
    exact hp _ hij
  by_cases hj : j = v
  · subst j
    exact (hp _ hij.symm).symm
  exact (hf.adj _ (mem_erase.mpr ⟨hi,mem_univ _⟩) _ (mem_erase.mpr ⟨hj,mem_univ _⟩)).mp hij

end

/-! ## The permutation supplied by the two support cards -/

section

open Finset Function
variable {V : Type} {G : SimpleGraph V} {C : Finset V} {f : V ≃ V}
  {x y i j : V} {n a b : ℕ}

private structure Chain (G : SimpleGraph V) (C : Finset V) (f : V ≃ V) (x y : V) (n : ℕ) : Prop where
  mem : ∀ i, i ∈ C ↔ f i ∈ C
  start : y ∈ C
  step : Moves G (C.erase x) G (C.erase y) f
  last : (⇑f)^[n] y = x
  before : ∀ a < n, (⇑f)^[a] y ≠ x
  first : f x = y

private def Off (f : V ≃ V) (y : V) (i : V) := ∀ a : ℕ, (⇑f)^[a] y ≠ i

private lemma chain_exists [Fintype V] (hx : x ∈ C) (hy : y ∈ C) (hxy : f x = y)
    (h : Moves G (C.erase x) G (C.erase y) f) : ∃ n, Chain G C f x y n := by
  have hh : ∃ n : ℕ, (⇑f)^[n] y = x := by
    let A := univ.filter (fun i => ∃ n : ℕ, (⇑f)^[n] y = i)
    have hs : A.image f ⊆ A := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨_,n,rfl⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,n+1,iterate_succ_apply' _ _ _⟩
    have hA := eq_of_subset_of_card_le hs (card_image_of_injective _ f.injective).ge
    have h₁ : f x ∈ A := mem_filter.mpr ⟨mem_univ _,0,hxy.symm⟩
    rw [← hA] at h₁
    obtain ⟨j,hj,he⟩ := mem_image.mp h₁
    exact (mem_filter.mp (show x ∈ A from (f.injective he) ▸ hj)).2
  refine ⟨Nat.find hh,⟨?_,hy,h,Nat.find_spec hh,fun i hi => Nat.find_min hh hi,hxy⟩⟩
  intro i
  by_cases hi : i = x
  · simp [hi,hxy,hx,hy]
  simpa [hi,← hxy] using h.mem i

private lemma Off.next (hv : Off f y i) (h : Chain G C f x y n) : Off f y (f i) := by
  intro a ha
  cases a with
  | zero =>
    have he := f.injective (h.first.trans ha)
    exact hv n (h.last.trans he)
  | succ a =>
    rw [iterate_succ_apply'] at ha
    exact hv a (f.injective ha)

private lemma Chain.mem_iter (h : Chain G C f x y n) (hi : i ∈ C) (a : ℕ) :
    (⇑f)^[a] i ∈ C := by
  induction a with
  | zero => exact hi
  | succ a ih => rw [iterate_succ_apply']; exact (h.mem _).mp ih

private lemma Off.iter (hv : Off f y i) (h : Chain G C f x y n) (a : ℕ) : Off f y ((⇑f)^[a] i) := by
  induction a with
  | zero => exact hv
  | succ a ih => rw [iterate_succ_apply']; exact ih.next h

private lemma Chain.obtain_index (h : Chain G C f x y n) (hi : ¬ Off f y i) :
    ∃ a ≤ n, (⇑f)^[a] y = i := by
  unfold Off at hi
  push Not at hi
  let a := Nat.find hi
  have he : (⇑f)^[a] y = i := Nat.find_spec hi
  refine ⟨a,?_,he⟩
  by_contra! hn
  have he' : (⇑f)^[n+1] y = y := by rw [iterate_succ_apply',h.last,h.first]
  apply Nat.find_min hi (show a-(n+1) < Nat.find hi from show a-(n+1) < a by omega)
  have e : (⇑f)^[a-(n+1)+(n+1)] y = i := by rwa [Nat.sub_add_cancel hn]
  rwa [iterate_add_apply,he'] at e

private lemma Chain.index_eq (h : Chain G C f x y n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (he : (⇑f)^[i] y = (⇑f)^[j] y) : i = j := by
  have le {c d : ℕ} (hd : d ≤ n) (e : (⇑f)^[c] y = (⇑f)^[d] y) : d ≤ c := by
    by_contra! hh
    have ht := congrArg ((⇑f)^[n-d]) e
    rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel hd,h.last] at ht
    exact h.before _ (by omega) ht
  exact le_antisymm (le hi he.symm) (le hj he)

private lemma Chain.advance (h : Chain G C f x y n) (hi : i ∈ C) (hj : j ∈ C) (b : ℕ)
    (hi' : ∀ a < b, (⇑f)^[a] i ≠ x) (hj' : ∀ a < b, (⇑f)^[a] j ≠ x) :
    G.Adj i j ↔ G.Adj ((⇑f)^[b] i) ((⇑f)^[b] j) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (ih (fun _ ha => hi' _ (by omega)) (fun _ ha => hj' _ (by omega))).trans
      (h.step.adj _ (mem_erase.mpr ⟨hi' b (by omega),h.mem_iter hi b⟩)
        _ (mem_erase.mpr ⟨hj' b (by omega),h.mem_iter hj b⟩))

end

/-! ## Reversing the cycle through the two supports -/

section

open Finset Function
variable {V : Type} {G H : SimpleGraph V} {C : Finset V} {f : V ≃ V}
  {x y i j : V} {n a b : ℕ}

private lemma Chain.inside (h : Chain G C f x y n) (ha : a ≤ b) (hb : b ≤ n) :
    G.Adj ((⇑f)^[a] y) ((⇑f)^[b] y) ↔ G.Adj ((⇑f)^[n-b+a] y) x := by
  have e := h.advance (h.mem_iter h.start a) (h.mem_iter h.start b) (n-b)
    (by intro u hu; rw [← iterate_add_apply]; exact h.before _ (by omega))
    (by intro u hu; rw [← iterate_add_apply]; exact h.before _ (by omega))
  rwa [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel hb,h.last] at e

private lemma Chain.both (h : Chain G C f x y n) (ha : a ≤ n) (hb : b ≤ n) :
    G.Adj ((⇑f)^[a] y) ((⇑f)^[b] y) ↔ G.Adj ((⇑f)^[n-a] y) ((⇑f)^[n-b] y) := by
  rcases le_total a b with e|e
  · rw [h.inside e hb,G.adj_comm ((⇑f)^[n-a] y),h.inside (Nat.sub_le_sub_left e n)
      (Nat.sub_le _ _),show n-(n-a)+(n-b) = n-b+a by omega]
  rw [G.adj_comm ((⇑f)^[a] y),h.inside e ha,h.inside (Nat.sub_le_sub_left e n)
    (Nat.sub_le _ _),show n-(n-b)+(n-a) = n-a+b by omega]

private lemma Chain.hit (h : Chain G C f x y n) (ha : a ≤ n) (hi : i ∈ C) (hn : Off f y i) :
    G.Adj ((⇑f)^[a] y) i ↔ G.Adj x ((⇑f)^[n-a] i) := by
  have e := h.advance (h.mem_iter h.start a) hi (n-a)
    (by intro u hu; rw [← iterate_add_apply]; exact h.before _ (by omega))
    (fun u _ he => hn.iter h u n (h.last.trans he.symm))
  rwa [← iterate_add_apply,Nat.sub_add_cancel ha,h.last] at e

private def EvenLinks (G : SimpleGraph V) (C : Finset V) (f : V ≃ V) (x y : V) :=
  ∀ i ∈ C, Off f y i → (G.Adj x i ↔ G.Adj x (f (f i)))

private lemma Chain.even (h : Chain G C f x y n) (he : EvenLinks G C f x y) (hi : i ∈ C)
    (hn : Off f y i) (k : ℕ) : G.Adj x i ↔ G.Adj x ((⇑f)^[k+k] i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+(k+1) = k+k+1+1 by omega,iterate_succ_apply',iterate_succ_apply']
    exact ih.trans (he _ (h.mem_iter hi _) (hn.iter h _))

private lemma Chain.across (h : Chain G C f x y n) (he : EvenLinks G C f x y) (ha : a ≤ n)
    (hi : i ∈ C) (hn : Off f y i) :
    G.Adj ((⇑f)^[a] y) i ↔ G.Adj ((⇑f)^[n-a] y) ((⇑f)^[n] i) := by
  rw [h.hit ha hi hn,h.hit (Nat.sub_le _ _) (h.mem_iter hi n) (hn.iter h n),
    ← iterate_add_apply]
  have e := h.even he (h.mem_iter hi (n-a)) (hn.iter h (n-a)) a
  rwa [← iterate_add_apply,show a+a+(n-a) = n-(n-a)+n by omega] at e

private def reverseAt (h : Chain G C f x y n) (i : V) :=
  if hi : ¬ Off f y i then (⇑f)^[n-(h.obtain_index hi).choose] y else (⇑f)^[n] i

private lemma Chain.rev (h : Chain G C f x y n) (ha : a ≤ n) :
    reverseAt h ((⇑f)^[a] y) = (⇑f)^[n-a] y := by
  have hh : ¬ Off f y ((⇑f)^[a] y) := fun hh => hh a rfl
  rw [reverseAt,dif_pos hh,h.index_eq (h.obtain_index hh).choose_spec.1 ha
    (h.obtain_index hh).choose_spec.2]

private lemma Chain.rev_off (h : Chain G C f x y n) (hi : Off f y i) :
    reverseAt h i = (⇑f)^[n] i := dif_neg (not_not.mpr hi)

private lemma Chain.rev_inj (h : Chain G C f x y n) : Injective (reverseAt h) := by
  intro i j he
  by_cases hi : Off f y i
  · rw [h.rev_off hi] at he
    by_cases hj : Off f y j
    · rw [h.rev_off hj] at he
      exact f.injective.iterate _ he
    obtain ⟨a,ha,rfl⟩ := h.obtain_index hj
    rw [h.rev ha] at he
    exact (hi.iter h _ _ he.symm).elim
  obtain ⟨a,ha,rfl⟩ := h.obtain_index hi
  rw [h.rev ha] at he
  by_cases hj : Off f y j
  · rw [h.rev_off hj] at he
    exact (hj.iter h _ _ he).elim
  obtain ⟨b,hb,rfl⟩ := h.obtain_index hj
  rw [h.rev hb] at he
  have := h.index_eq (Nat.sub_le _ _) (Nat.sub_le _ _) he
  rw [show a = b by omega]

private lemma Chain.rev_mem (h : Chain G C f x y n) (i : V) : i ∈ C ↔ reverseAt h i ∈ C := by
  by_cases hi : Off f y i
  · rw [h.rev_off hi]
    have e (a : ℕ) : i ∈ C ↔ (⇑f)^[a] i ∈ C := by
      induction a with
      | zero => rfl
      | succ a ih => rw [iterate_succ_apply',← h.mem]; exact ih
    exact e _
  obtain ⟨a,ha,rfl⟩ := h.obtain_index hi
  rw [h.rev ha]
  exact iff_of_true (h.mem_iter h.start _) (h.mem_iter h.start _)

private lemma Chain.rev_adj (h : Chain G C f x y n) (he : EvenLinks G C f x y)
    (hi : i ∈ C) (hj : j ∈ C) : G.Adj i j ↔ G.Adj (reverseAt h i) (reverseAt h j) := by
  by_cases hu : Off f y i
  · rw [h.rev_off hu]
    by_cases hv : Off f y j
    · rw [h.rev_off hv]
      exact h.advance hi hj n (fun a _ e => hu.iter h a n (h.last.trans e.symm))
        (fun a _ e => hv.iter h a n (h.last.trans e.symm))
    obtain ⟨a,ha,rfl⟩ := h.obtain_index hv
    rw [G.adj_comm i,G.adj_comm ((⇑f)^[n] i),h.rev ha]
    exact h.across he ha hi hu
  obtain ⟨a,ha,rfl⟩ := h.obtain_index hu
  rw [h.rev ha]
  by_cases hv : Off f y j
  · rw [h.rev_off hv]
    exact h.across he ha hj hv
  obtain ⟨b,hb,rfl⟩ := h.obtain_index hv
  rw [h.rev hb]
  exact h.both ha hb

private theorem Moves.reflect [Fintype V] (h : Moves G (C.erase x) G (C.erase y) f)
    (hx : x ∈ C) (hy : y ∈ C) (hf : f x = y) (he : EvenLinks G C f x y) :
    ∃ g : V ≃ V, Moves G C G C g ∧ g x = y := by
  obtain ⟨n,hh⟩ := chain_exists hx hy hf h
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hh.rev_inj),
    ⟨hh.rev_mem,fun _ hi _ hj => hh.rev_adj he hi hj⟩,?_⟩
  change reverseAt hh x = y
  exact (congrArg (reverseAt hh) hh.last.symm).trans
    ((hh.rev le_rfl).trans (by rw [Nat.sub_self]; rfl))

end

/-! ## Expressing the remaining conditions intrinsically -/

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ : V ≃ V}
  {C D : Finset V} {p q : V → V} {r s : V → T} {u x y : V}

private lemma MatchDeck.no_good (h : MatchDeck G H σ) (hn : ¬ Nonempty (G ≃g H)) :
    ∀ v, (∀ i, G.Adj v i → (G.neighborSet i).ncard = 2) →
      ∃ i, G.Adj v i ∧ ∀ j, G.Adj i j → j ≠ v → ¬ G.Adj v j →
        2 ≤ (G.neighborSet j).ncard → NearLeaf G (G.neighborSet j).ncard := by
  intro v hv
  by_contra! hk
  exact hn (h.restore (v := v) ⟨hv,hk⟩)

private lemma Crown.active_iff (hc : Crown G univ C p r) (hx : x ∈ C) :
    r x ≠ tip ↔ ∃ v ∉ C, G.Adj x v := by
  constructor
  · intro hr
    have hp := hc.fits _ hx
    have ht : 0 < (nbr G (cell univ p x) x).card :=
      Nat.pos_of_ne_zero (mt hp.root_zero.mp hr)
    obtain ⟨v,hv⟩ := card_pos.mp ht
    obtain ⟨hm,ha⟩ := mem_filter.mp hv
    exact ⟨v,fun hh => ha.ne ((in_cell.mp hm).2.symm.trans (hc.fix _ hh)),ha⟩
  rintro ⟨v,hv,ha⟩
  have hh := hc.locality (mem_univ _) hv (mem_univ _) ha.symm
  rw [hc.fix _ hx] at hh
  rw [hh]
  exact hc.alone hv

private lemma Crown.active_eq (hc : Crown G univ C p r) :
    (C.filter fun x => ∃ v ∉ C, G.Adj x v) = occupied C r := by
  ext i
  rw [mem_filter,occ_mem]
  exact and_congr_right fun hi => (hc.active_iff hi).symm

private lemma Crown.short (hc : Crown G univ C p r) (hv : ∃ i ∈ C, r i = up tip) :
    ∃ u ∉ C, ∃ x ∈ C, LeafAt G u x ∧ ∀ v ∉ C, G.Adj x v → v = u := by
  obtain ⟨x,hx,ht⟩ := hv
  obtain ⟨u,hu,_,h,hcell⟩ := hc.pair hx ht
  refine ⟨u,hu,x,hx,h,?_⟩
  intro v hv ha
  have hh := hc.locality (mem_univ _) hv (mem_univ _) ha.symm
  rw [hc.fix _ hx] at hh
  have hi : v ∈ cell univ p x := in_cell.mpr ⟨mem_univ _,hh.symm⟩
  rw [hcell,mem_insert,mem_singleton] at hi
  exact hi.resolve_left (fun e => hv (e.symm ▸ hx))

end

/-! ## Graphs with at most one independent cycle -/

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {C : Finset V}
  {p : V → V} {r : V → T} {x : V}

private lemma Forest.root_degree (g : Forest G univ C p r) (hx : x ∈ C) :
    (G.neighborSet x).ncard =
      (nbr G (cell univ p x) x).card + (nbr G C x).card := by
  have h₁ : nbr G univ x = nbr G (cell univ p x) x ∪ nbr G C x := by
    ext i
    simp only [nbr,mem_filter,mem_union]
    constructor
    · rintro ⟨hi,ha⟩
      by_cases hh : i ∈ C
      · exact .inr ⟨hh,ha⟩
      exact .inl ⟨in_cell.mpr ⟨hi,(g.locality hi hh (mem_univ _) ha.symm).symm.trans
        (g.fix _ hx)⟩,ha⟩
    exact fun h => ⟨mem_univ _,h.elim And.right And.right⟩
  rw [← nbr_all,h₁,card_union_of_disjoint]
  refine disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  exact ha.ne ((in_cell.mp hi).2.symm.trans (g.fix _ (mem_filter.mp hi').1))

private lemma Forest.totals (g : Forest G univ C p r) (hx : x ∈ C) :
    (∑ i ∈ cell univ p x, (G.neighborSet i).ncard) + 2 =
      2 * (cell univ p x).card + (nbr G C x).card := by
  have hp := g.fits _ hx
  have e (i) (hi : i ∈ cell univ p x) :
      (G.neighborSet i).ncard = (nbr G (cell univ p x) i).card +
        if i = x then (nbr G C x).card else 0 := by
    by_cases hh : i = x
    · subst i
      rw [if_pos rfl,g.root_degree hx]
    rw [if_neg hh,add_zero,← nbr_all,g.deg_cell hi hh]
  rw [sum_congr rfl (fun i hi => e i hi),sum_add_distrib]
  simp only [sum_ite_eq',hp.mem,if_true]
  have := hp.sum_degree
  omega

private lemma Forest.surplus (g : Forest G univ C p r) :
    2 * G.edgeSet.ncard + 2 * C.card =
      2 * Fintype.card V + ∑ i ∈ C, (nbr G C i).card := by
  have a : ∑ x ∈ C, ∑ i ∈ cell univ p x, (G.neighborSet i).ncard = 2 * G.edgeSet.ncard :=
    (Finset.sum_fiberwise_of_maps_to g.proj _).trans (sum_deg G)
  have b : ∑ x ∈ C, (cell univ p x).card = Fintype.card V := by
    have e := Finset.sum_fiberwise_of_maps_to g.proj (fun _ => (1 : ℕ))
    simpa [cell] using e
  have h := Finset.sum_congr (s₁ := C) rfl (fun x hx => g.totals hx)
  rw [sum_add_distrib,a,sum_const,smul_eq_mul,mul_comm C.card,sum_add_distrib,← mul_sum,b] at h
  exact h

private lemma Crown.no_excess (g : Crown G univ C p r) (h : G.edgeSet.ncard ≤ Fintype.card V) :
    ∀ i ∈ C, (nbr G C i).card = 2 := by
  intro i hi
  apply le_antisymm _ (g.thick _ hi)
  by_contra! hn
  have he := sum_lt_sum (s := C) (f := fun _ => 2) (g := fun j => (nbr G C j).card)
    (fun _ hj => g.thick _ hj) ⟨i,hi,hn⟩
  rw [sum_const,smul_eq_mul] at he
  have := g.toForest.surplus
  omega

/-- Reconstruction up through the unicyclic case, without any minor hypothesis. -/
theorem sparse_reconstruction (hn : 5 ≤ Fintype.card V) (hg : G.Connected)
    (hd : SameDeck G H) (hs : G.edgeSet.ncard ≤ Fintype.card V) : Nonempty (G ≃g H) := by
  obtain ⟨σ₀,hσ₀⟩ := id hd
  have hh : H.Connected := conn_of_conn (by omega) σ₀.symm
    (fun i => by
      obtain ⟨e⟩ := hσ₀ (σ₀.symm i)
      rw [σ₀.apply_symm_apply] at e
      exact ⟨e.symm⟩) hg
  by_cases hleaf : ∃ v : V, (G.neighborSet v).ncard = 1
  · by_contra hno
    obtain ⟨C,D,p,q,r,s,g,k,he,_,_,hv,_⟩ := residual hn hd hg hh hleaf hno
    obtain ⟨_,h⟩ := match_deck (by omega) hd
    exact hno (h.round g k (g.round hg (g.no_excess hs)) hh he hv)
  obtain ⟨σ,hσ⟩ := hd
  have hv : 3 ≤ Fintype.card V := by omega
  have he := deg_eq hv σ hσ
  obtain ⟨v⟩ := hg.nonempty
  by_cases hz : ∃ i, (G.neighborSet i).ncard = 0
  · obtain ⟨i,hi⟩ := hz
    refine PartialTwoTree.theory_degree_forced_iso G H σ hσ he ⟨i,?_⟩
    intro u hu
    have hz' := (Set.ncard_pos (Set.toFinite (G.neighborSet i))).mpr ⟨u,hu⟩
    omega
  have ht : Thick G univ := by
    intro i _
    have h₀ : (G.neighborSet i).ncard ≠ 0 := fun e => hz ⟨_,e⟩
    have h₁ : (G.neighborSet i).ncard ≠ 1 := fun e => hleaf ⟨_,e⟩
    rw [nbr_all]
    omega
  have hc : Crown G univ univ id (fun _ => tip) := ⟨forest_first G univ,ht⟩
  have h₂ (i) : (G.neighborSet i).ncard = 2 := (nbr_all _ _).symm.trans
    (hc.no_excess hs i (mem_univ _))
  exact PartialTwoTree.theory_degree_forced_iso G H σ hσ he
    ⟨v,by intro u _ w _ _; rw [h₂ u,h₂ w]; decide⟩

end

/-! ## Connected parts and minimal paths -/

section

open Finset
variable {V : Type} {G : SimpleGraph V} {S A B C : Finset V} {a b c i j x : V}

private def Linked (G : SimpleGraph V) (A : Finset V) :=
  ∀ P : V → Prop, ∀ i ∈ A, P i → (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → P u → P v) →
    ∀ j ∈ A, P j

private lemma connected_linked (h : (G.induce (↑A : Set V)).Connected) : Linked G A := by
  intro P i hi hp hs j hj
  by_contra hn
  obtain ⟨w⟩ := h.preconnected ⟨i,hi⟩ ⟨j,hj⟩
  obtain ⟨u,hu,v,hv,ha⟩ := PartialTwoTree.walk_crosses_set
    {u : (↑A : Set V) | P u} w hp hn
  exact hv (hs _ u.property _ v.property ha hu)

private lemma Linked.connected (h : Linked G A) (ha : a ∈ A) :
    (G.induce (↑A : Set V)).Connected := by
  let H := G.induce (↑A : Set V)
  let _ : Nonempty (↑A : Set V) := ⟨⟨a,ha⟩⟩
  refine ⟨fun i j => ?_⟩
  let P := fun v => ∃ w : (↑A : Set V), w.val = v ∧ H.Reachable i w
  obtain ⟨w,he,ht⟩ := h P i i.property ⟨i,rfl,.rfl⟩ (by
    rintro u hu v hv huv ⟨l,rfl,hl⟩
    exact ⟨⟨v,hv⟩,rfl,hl.trans (SimpleGraph.Adj.reachable (G := H) huv)⟩) j j.property
  exact (show w = j from Subtype.ext he) ▸ ht

private lemma Linked.out (h : Linked G A) (hs : B ⊆ A) (hb : b ∈ B) (ha : a ∈ A) (hne : a ∉ B) :
    ∃ i ∈ B, ∃ j ∈ A, j ∉ B ∧ G.Adj i j := by
  by_contra! hn
  exact hne (h (· ∈ B) b (hs hb) hb (fun _ _ _ hv ha hu =>
    Classical.byContradiction fun h' => hn _ hu _ hv h' ha) a ha)

private lemma component_at (G : SimpleGraph V) (ha : a ∈ A) :
    ∃ B, a ∈ B ∧ Linked G B ∧ Piece G B A := by
  let R := fun i => ∀ P : V → Prop, P a →
    (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → P u → P v) → P i
  let B := A.filter R
  have ha' : a ∈ B := mem_filter.mpr ⟨ha,fun _ h _ => h⟩
  have hs : B ⊆ A := filter_subset _ _
  have he (i) (hi : i ∈ B) (j) (hj : j ∈ A) (ha : G.Adj i j) : j ∈ B :=
    mem_filter.mpr ⟨hj,fun P hp ht => ht _ (hs hi) _ hj ha ((mem_filter.mp hi).2 P hp ht)⟩
  refine ⟨_,ha',?_,hs,he⟩
  intro P i hi hpi ht j hj
  have go (Q : V → Prop) (hq : Q a)
      (hQ : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → Q u → Q v) (v) (hv : v ∈ B) : Q v := by
    have hv' : R v := (mem_filter.mp hv).2
    exact (hv' (fun k => k ∈ B ∧ Q k) ⟨ha',hq⟩ (by
      rintro i _ j hj ha ⟨hi,hp⟩
      have hj' := he _ hi _ hj ha
      exact ⟨hj',hQ _ hi _ hj' ha hp⟩)).2
  have hpa : P a := by
    by_contra hn
    exact go (fun k => ¬ P k) hn
      (fun _ hu _ hv ha h => mt (ht _ hv _ hu ha.symm) h) i hi hpi
  exact go P hpa ht j hj

private lemma Linked.remainder (h : Linked G S) (hx : x ∈ S) (hp : Piece G A (S.erase x)) :
    Linked G (S \ A) := by
  have h₁ : x ∈ S \ A := mem_sdiff.mpr ⟨hx,fun he => (mem_erase.mp (hp.1 he)).1 rfl⟩
  obtain ⟨B,hb,hB,hq⟩ := component_at G h₁
  have heq : S \ A = B := by
    refine Finset.Subset.antisymm ?_ hq.1
    intro i hi
    obtain ⟨hi,hne⟩ := mem_sdiff.mp hi
    have hu := h (fun v => v ∈ A ∨ v ∈ B) x hx (.inr hb) (by
      intro u hu v hv ha hp'
      by_cases hv' : v ∈ A
      · exact .inl hv'
      have hh : v ∈ S \ A := mem_sdiff.mpr ⟨hv,hv'⟩
      rcases hp' with hp'|hp'
      · by_cases he : v = x
        · exact .inr (he.symm ▸ hb)
        exact .inl (hp.2 _ hp' _ (mem_erase.mpr ⟨he,hv⟩) ha)
      · exact .inr (hq.2 _ hp' _ hh ha)) i hi
    exact hu.resolve_left hne
  rwa [heq]

private lemma Linked.within (h : Linked G A) (hp : Piece G B S) (hs : A ⊆ S)
    (ha : a ∈ A) (hb : a ∈ B) : A ⊆ B :=
  fun _ hi => h (· ∈ B) _ ha hb (fun _ _ _ hj ha hi => hp.2 _ hi _ (hs hj) ha) _ hi

private def SplitAt (G : SimpleGraph V) (S : Finset V) (a b i j : V) :=
  ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ Linked G A ∧ Linked G B ∧
    a ∈ A ∧ b ∈ B ∧ i ∈ A ∧ j ∈ B ∧ ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

private def MinimalLink (G : SimpleGraph V) (S : Finset V) (a b : V) :=
  Linked G S ∧ a ∈ S ∧ b ∈ S ∧ ∀ B ⊂ S, a ∈ B → b ∈ B → ¬ Linked G B

private lemma MinimalLink.parts (h : MinimalLink G S a b) (hi : i ∈ S) (hne : i ≠ a) :
    ∃ A, a ∈ A ∧ Linked G A ∧ Piece G A (S.erase i) ∧ b ∉ A ∧ ∃ v ∈ A, G.Adj v i := by
  obtain ⟨A,ha,hA,hp⟩ := component_at G (mem_erase.mpr ⟨Ne.symm hne,h.2.1⟩)
  have hs := hp.1.trans (erase_subset _ _)
  have hn : i ∉ A := fun hi => (mem_erase.mp (hp.1 hi)).1 rfl
  obtain ⟨v,hv,w,hw,hw',he⟩ := h.1.out hs ha hi hn
  have heq : w = i := by
    by_contra hh
    exact hw' (hp.2 _ hv _ (mem_erase.mpr ⟨hh,hw⟩) he)
  exact ⟨_,ha,hA,hp,fun hb =>
    h.2.2.2 A ⟨hs,fun hh => hn (hh hi)⟩ ha hb hA,_,hv,heq ▸ he⟩

private lemma MinimalLink.split (h : MinimalLink G S a b) (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) : SplitAt G S a b i j ∨ SplitAt G S a b j i := by
  have split (i j : V) (hi : i ∈ S) (hj : j ∈ S) (hia : i ≠ a) (hij : i ≠ j)
      (hn : ¬ SplitAt G S a b j i) : SplitAt G S a b i j := by
    obtain ⟨A,ha,hA,hp,hb,v,hv,hvi⟩ := h.parts hi hia
    have hs := hp.1.trans (erase_subset _ _)
    have hj' : j ∉ A := fun h' => hn ⟨_,_,hs,sdiff_subset,Finset.disjoint_sdiff,
      hA,h.1.remainder hi hp,ha,mem_sdiff.mpr ⟨h.2.2.1,hb⟩,h',
      mem_sdiff.mpr ⟨hi,fun hh => (mem_erase.mp (hp.1 hh)).1 rfl⟩,
      v,hv,i,mem_sdiff.mpr ⟨hi,fun hh => (mem_erase.mp (hp.1 hh)).1 rfl⟩,hvi⟩
    have hja : j ≠ a := fun hh => hj' (hh.symm ▸ ha)
    obtain ⟨B,ha',hB,hq,hb',w,hw,hwj⟩ := h.parts hj hja
    have hab : A ⊆ B := hA.within hq (fun _ ht => mem_erase.mpr
      ⟨fun he => hj' (he ▸ ht),hs ht⟩) ha ha'
    have hi' := hq.2 _ (hab hv) _ (mem_erase.mpr ⟨hij,hi⟩) hvi
    have hjb : j ∈ S \ B := mem_sdiff.mpr ⟨hj,fun hh => (mem_erase.mp (hq.1 hh)).1 rfl⟩
    exact ⟨_,_,hq.1.trans (erase_subset _ _),sdiff_subset,Finset.disjoint_sdiff,
      hB,h.1.remainder hj hq,ha',mem_sdiff.mpr ⟨h.2.2.1,hb'⟩,hi',hjb,w,hw,j,hjb,hwj⟩
  by_cases hh : i = a
  · by_cases hh' : SplitAt G S a b i j
    · exact .inl hh'
    exact .inr (split j i hj hi (fun he => hne (hh.trans he.symm)) hne.symm hh')
  by_cases hh' : SplitAt G S a b j i
  · exact .inr hh'
  exact .inl (split i j hi hj hh hne hh')

end

/-! ## Separating connected sets -/

section

open Finset
variable {V : Type} {G : SimpleGraph V} {S A B C T L : Finset V} {a b c i j x : V}

private lemma Linked.insert_vertex (h : Linked G A) (hi : i ∈ A) (he : G.Adj i j) :
    Linked G (insert j A) := by
  intro P u hu hp hs v hv
  have hp' : ∀ k ∈ A, P k := by
    have ha : ∃ k ∈ A, P k := by
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨i,hi,hs _ (mem_insert_self _ _) _ (mem_insert_of_mem hi) he.symm hp⟩
      exact ⟨_,hu,hp⟩
    obtain ⟨k,hk,hpk⟩ := ha
    exact h P _ hk hpk (fun _ hu _ hv => hs _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv))
  rcases mem_insert.mp hv with rfl|hv
  · exact hs _ (mem_insert_of_mem hi) _ (mem_insert_self _ _) he (hp' _ hi)
  exact hp' _ hv

private def Contact (G : SimpleGraph V) (A B : Finset V) :=
  ∃ i ∈ A, ∃ j ∈ B, G.Adj i j

private lemma Contact.rev (h : Contact G A B) : Contact G B A := by
  obtain ⟨i,hi,j,hj,ha⟩ := h
  exact ⟨j,hj,i,hi,ha.symm⟩

private def Between (G : SimpleGraph V) (S : Finset V) (x a b : V) :=
  ∀ T ⊆ S, Linked G T → a ∈ T → b ∈ T → x ∈ T

private lemma Between.rev (h : Between G S x a b) : Between G S x b a :=
  fun _ ht hl hb ha => h _ ht hl ha hb

private lemma linked_minimal (hl : Linked G T) (ha : a ∈ T) (hb : b ∈ T) :
    ∃ A ⊆ T, MinimalLink G A a b := by
  let L := T.powerset.filter (fun A => Linked G A ∧ a ∈ A ∧ b ∈ A)
  have ht : T ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),hl,ha,hb⟩
  obtain ⟨A,hA,hm⟩ := exists_min_image L Finset.card ⟨_,ht⟩
  obtain ⟨hA,h₁,h₂,h₃⟩ := mem_filter.mp hA
  have hs := mem_powerset.mp hA
  exact ⟨_,hs,h₁,h₂,h₃,fun B hh ha hb hl => (card_lt_card hh).not_ge
    (hm B (mem_filter.mpr ⟨mem_powerset.mpr (hh.1.trans hs),hl,ha,hb⟩))⟩

private lemma Between.barrier (h : ∀ i ∈ C, ∀ j ∈ S, j ∉ C → G.Adj i j → j = x)
    (hc : c ∈ C) (ha : a ∉ C) : Between G S x a c := by
  intro T ht hl ha' hc'
  by_contra hn
  have hh := hl (· ∈ C) _ hc' hc (by
    intro i _ j hj he hi
    by_contra hne
    exact hn ((h i hi j (ht hj) hne he) ▸ hj)) _ ha'
  exact ha hh

end

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

/-! ## Aligning the cards at the support of a unique leaf -/

section

/-- Align the cards at the support. Both graphs then have the same vertex
for the leaf, the same support, and the same graph off the support. -/
private structure Aligned (G H : SimpleGraph V) (σ : V ≃ V) (U : Finset V) (u x : V) : Prop where
  deck : MatchDeck G H σ
  leaf : LeafAt G u x
  leaf' : LeafAt H u x
  thick : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard
  agree : Agree G H univ x
  at_u : σ u = u
  at_x : σ x = x
  part : ∀ i, i ∈ U ↔ i ≠ u ∧ i ≠ x

private theorem MatchDeck.pin_support (hd : MatchDeck G H σ) (h : LeafAt G u x)
    (ht : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard) :
    ∃ K τ, Nonempty (K ≃g H) ∧ Aligned G K τ ((univ.erase u).erase x) u x := by
  obtain ⟨K,τ,he,h',hτ,ha⟩ := hd.normalize x
  have hh : K.neighborSet u ⊆ {x} := fun i hi => by
    by_contra hix
    exact hix ((h _).mp ((ha _ (mem_univ _) h.ne _ (mem_univ _) hix).mpr hi))
  have hu : τ u = u := by
    by_contra hn
    have h₁ := ht (τ.symm u) (by rw [Ne,Equiv.symm_apply_eq]; exact Ne.symm hn)
    rw [h'.1,τ.apply_symm_apply] at h₁
    have h₂ := Set.ncard_le_ncard hh (Set.toFinite _)
    rw [Set.ncard_singleton] at h₂
    omega
  have hk : (K.neighborSet u).ncard = 1 := by rw [← hu,← h'.1]; exact h.deg
  obtain ⟨y,hy⟩ := exists_parent hk
  have hyx : y = x := hh hy.edge
  subst y
  exact ⟨K,τ,he,h',h,hy,ht,ha,hu,hτ,
    by intro i; simp [and_comm]⟩

omit [Fintype V] in
private lemma paste_injective (h : ∀ i ∈ A, ∀ j ∉ A, f i ≠ g j) :
    Function.Injective (fun i => if i ∈ A then f i else g i) := by
  intro i j hij
  dsimp only at hij
  split_ifs at hij with hi hj hj
  · exact f.injective hij
  · exact (h _ hi _ hj hij).elim
  · exact (h _ hj _ hi hij.symm).elim
  exact g.injective hij

private lemma MatchDeck.paste (hd : MatchDeck G H σ)
    (ha : CopyPart G A H f)
    (hb : ∀ i ∉ A, ∀ j ∉ A, G.Adj i j → H.Adj (g i) (g j))
    (hdj : ∀ i ∈ A, ∀ j ∉ A, f i ≠ g j)
    (hc : ∀ i ∈ A, ∀ j ∉ A, G.Adj i j → H.Adj (f i) (g j)) :
    Nonempty (G ≃g H) := by
  apply hd.iso_of_edges (Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (paste_injective hdj)))
  intro i j hij
  change H.Adj (if i ∈ A then f i else g i) (if j ∈ A then f j else g j)
  split_ifs with hi hj hj
  · exact (ha _ hi _ hj).mp hij
  · exact hc _ hi _ hj hij
  · exact (hc _ hj _ hi hij.symm).symm
  exact hb _ hi _ hj hij

private lemma Aligned.two (h : Aligned G H σ U u x) (hi : i ∈ U) : 2 ≤ (H.neighborSet i).ncard := by
  have hh := h.thick (σ.symm i) (by
    rw [Ne,Equiv.symm_apply_eq,h.at_u]
    exact ((h.part _).mp hi).1)
  rwa [h.deck.1,σ.apply_symm_apply] at hh

private lemma Aligned.shape (h : Aligned G H σ U u x) (hi : i ∈ U) (hj : j ∈ U) :
    G.Adj i j ↔ H.Adj i j :=
  h.agree _ (mem_univ _) ((h.part _).mp hi).2 _ (mem_univ _) ((h.part _).mp hj).2

private lemma Aligned.parent (h : Aligned G H σ U u x)
    (hu : u ∈ A) (hx : x ∈ A) (hf : CopyPart G A H f) (he : f u = σ u) :
    f x = x := by
  have ha := (hf _ hu _ hx).mp h.leaf.edge
  rw [he,h.at_u] at ha
  exact (h.leaf' _).mp ha

private lemma Aligned.holds (h : Aligned G H σ U u x) (hf : f u = σ u) (hx : f x = x) (i : V) :
    i ∈ U ↔ f i ∈ U := by
  rw [h.at_u] at hf
  rw [h.part,h.part]
  have he (j : V) (he' : f j = j) : f i ≠ j ↔ i ≠ j := by
    conv => lhs; rhs; rw [← he']
    exact f.injective.ne_iff
  rw [he _ hf,he _ hx]

/-- Every copy of the indicated induced part inside U has the same image. -/
private def Fixed (G : SimpleGraph V) (U D : Finset V) : Prop :=
  D ⊆ U ∧ ∀ f : V ≃ V, D.image f ⊆ U → CopyPart G D G f → D.image f = D

private def ExitAt (G : SimpleGraph V) (U D : Finset V) (z : V) : Prop :=
  ∀ i ∈ D, ∀ j ∈ U \ D, G.Adj i j → i = z

private lemma Aligned.fixed (h : Aligned G H σ U u x) (hD : Fixed G U D)
    (hs : D ⊆ A) (hc : CopyPart G A H f) (hf : f u = σ u) (hx : f x = x) : D.image f = D := by
  have hi (i) (hi : i ∈ D) : f i ∈ U := (h.holds hf hx _).mp (hD.1 hi)
  exact hD.2 f (by rintro i hi'; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'; exact hi _ hj)
    (fun _ hv _ hw => (hc _ (hs hv) _ (hs hw)).trans (h.shape (hi _ hv) (hi _ hw)).symm)

omit [Fintype V] in
private lemma mem_stable (he : D.image f = D) (i : V) : i ∈ D ↔ f i ∈ D :=
  ⟨fun hi => he ▸ mem_image_of_mem f hi,fun hi => by
    obtain ⟨j,hj,h'⟩ := mem_image.mp (he.symm ▸ hi : f i ∈ D.image f)
    exact (f.injective h') ▸ hj⟩

private lemma Aligned.exit (h : Aligned G H σ U u x) (hD : Fixed G U D) (hex : ExitAt G U D z)
    (hs : D ⊆ A) (hc : CopyPart G A H f) (hf : f u = σ u) (hx : f x = x)
    (hz : z ∈ D) (hj : j ∈ U \ D) (hj' : j ∈ A) (ha : G.Adj z j) : f z = z := by
  have he := mem_stable (h.fixed hD hs hc hf hx)
  have h₁ := (he z).mp hz
  have h₂ := (h.holds hf hx j).mp (mem_sdiff.mp hj).1
  exact hex _ h₁ _ (mem_sdiff.mpr ⟨h₂,mt (he j).mpr (mem_sdiff.mp hj).2⟩)
    ((h.shape (hD.1 h₁) h₂).mpr ((hc _ (hs hz) _ hj').mp ha))

end

/-! ## Joining two induced parts over a fixed intersection -/

section

private lemma over_complement {e : V ≃ V} (h : A ∪ B.image e = Finset.univ)
    (he : ∀ i ∈ A, i ∈ B → e i ∈ A) :
    ∀ i ∉ A, e i ∉ A := by
  have hs : Aᶜ ⊆ Aᶜ.image e := by
    intro i hi
    have h' := mem_compl.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp
      ((mem_union.mp (show i ∈ A ∪ B.image e from h.symm ▸ mem_univ _)).resolve_left h')
    exact mem_image.mpr ⟨_,mem_compl.mpr (fun hj' => h' (he j hj' hj)),rfl⟩
  have h' := Finset.eq_of_subset_of_card_le hs card_image_le
  exact fun i hi => mem_compl.mp ((mem_stable h'.symm i).mp (mem_compl.mpr hi))

private lemma Aligned.two_panels (h : Aligned G H σ U u x) (hD : Fixed G U D)
    (hex : ExitAt G U D z) (hz : z ∈ D)
    (ha : Sound G A u) (hb : Sound G B u) (hxa : x ∈ A) (hxb : x ∈ B)
    (ha' : A ≠ univ) (hb' : B ≠ univ)
    (hab : A ∪ B = univ) (hs : D ⊆ A) (ht : D ⊆ B)
    (hinter : ∀ i ∈ A, i ∈ B → i = u ∨ i = x ∨ i ∈ D)
    (he : Covers G A B)
    (w₁ : ∃ i ∈ U \ D, i ∈ A ∧ G.Adj z i)
    (w₂ : ∃ i ∈ U \ D, i ∈ B ∧ G.Adj z i) : Nonempty (G ≃g H) := by
  obtain ⟨e,f,hc,⟨⟨hf,hfu⟩,hg,hgu⟩⟩ := h.deck.span h.leaf.deg ha hb ha' hb' hab
  let g := e.trans f
  have hfx := h.parent ha.1 hxa hf hfu
  have hgx := h.parent hb.1 hxb hg hgu
  obtain ⟨v,hv,hv',hvz⟩ := w₁
  obtain ⟨w,hw,hw',hwz⟩ := w₂
  have hfz := h.exit hD hex hs hf hfu hfx hz hv hv' hvz
  have hgz := h.exit hD hex ht hg hgu hgx hz hw hw' hwz
  have hn := over_complement hc (by
    intro i hi hi'
    rcases hinter i hi hi' with rfl|rfl|hi''
    · rwa [show e i = i from f.injective (hgu.trans hfu.symm)]
    · rwa [show e i = i from f.injective (hgx.trans hfx.symm)]
    exact hs ((mem_stable (h.fixed hD hs hf hfu hfx) (e i)).mpr
      ((mem_stable (h.fixed hD ht hg hgu hgx) i).mp hi'')))
  have hout (i : V) (hi : i ∉ A) : i ∈ B :=
    (mem_union.mp (show i ∈ A ∪ B from hab.symm ▸ mem_univ _)).resolve_left hi
  refine h.deck.paste (g := g) hf (fun _ hi _ hj => (hg _ (hout _ hi) _ (hout _ hj)).mp)
    (fun i hi j hj he => hn j hj ((f.injective he) ▸ hi)) ?_
  intro i hi j hj hij
  have h₁ := (he i j hij).resolve_left (fun hh => hj hh.2)
  have h₂ : f i = g i := by
    rcases hinter i hi h₁.1 with rfl|rfl|hD'
    · exact hfu.trans hgu.symm
    · exact hfx.trans hgx.symm
    have hj' : j ∈ U \ D := mem_sdiff.mpr ⟨(h.part _).mpr
      ⟨fun e => hj (e.symm ▸ ha.1),fun e => hj (e.symm ▸ hxa)⟩,mt (@hs j) hj⟩
    rw [hex i hD' j hj' hij]
    exact hfz.trans hgz.symm
  rw [h₂]
  exact (hg _ h₁.1 _ h₁.2).mp hij

end

/-! ## Following a tree attached to the core of the remainder -/

section

omit [Fintype V] in
private lemma at_least_two {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (h₁ : G.Adj i a) (h₂ : G.Adj i b) : 2 ≤ (nbr G A i).card :=
  one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,h₁⟩,b,mem_filter.mpr ⟨hb,h₂⟩,hne⟩

omit [Fintype V] in
private lemma MinimalLink.deg (h : MinimalLink G A x y) (hi : i ∈ A) (hx : i ≠ x) (hy : i ≠ y) :
    2 ≤ (nbr G A i).card := by
  obtain ⟨B,hx',hB,hp,hy',v,hv,hv'⟩ := h.parts hi hx
  have hr : MinimalLink G A y x := ⟨h.1,h.2.2.1,h.2.1,
    fun S hs hy hx => h.2.2.2 S hs hx hy⟩
  obtain ⟨C,hy'',hC,hq,_,w,hw,hw'⟩ := hr.parts hi hy
  have hvw : v ≠ w := by
    intro he
    subst w
    exact hy' (hC.within hp hq.1 hw hv hy'')
  exact at_least_two (mem_erase.mp (hp.1 hv)).2 (mem_erase.mp (hq.1 hw)).2 hvw hv'.symm hw'.symm

private structure Trunk (G : SimpleGraph V) (U D : Finset V) (z : V) : Prop where
  fixed : Fixed G U D
  mem : z ∈ D
  exit : ExitAt G U D z
  degree : ∀ i ∈ D, 2 ≤ (nbr G D i).card + if i = z then 1 else 0
  sparse : ∀ A ⊆ U \ D, A.Nonempty → ∃ i ∈ A, (nbr G (D ∪ A) i).card ≤ 1

omit [Fintype V] in
private lemma Trunk.separate (h : Trunk G U D z) (hl : Linked G A) (ha : A ⊆ U \ D)
    (hi : i ∈ A) (hj : j ∈ A) (hzi : G.Adj z i) (hzj : G.Adj z j) : i = j := by
  by_contra hn
  obtain ⟨B,hB,hm⟩ := linked_minimal hl hi hj
  obtain ⟨k,hk,hsmall⟩ := h.sparse B (hB.trans ha) ⟨_,hm.2.1⟩
  apply Nat.not_le_of_gt _ hsmall
  change 2 ≤ _
  have main (hzk : G.Adj z k) : 2 ≤ (nbr G (D ∪ B) k).card := by
    obtain ⟨v,hv,hvk⟩ : ∃ v ∈ B, v ≠ k := by
      by_cases he : i = k
      · exact ⟨j,hm.2.2.1,by rw [← he]; exact Ne.symm hn⟩
      exact ⟨i,hm.2.1,he⟩
    obtain ⟨w,hw,t,ht,_,hwt⟩ := hm.1.out (singleton_subset_iff.mpr hk)
      (mem_singleton_self _) hv (mt mem_singleton.mp hvk)
    rw [mem_singleton.mp hw] at hwt
    exact at_least_two (mem_union_left _ h.mem) (mem_union_right _ ht)
      (fun e => (mem_sdiff.mp (ha (hB ht))).2 (e ▸ h.mem)) hzk.symm hwt
  by_cases he : k = i
  · exact main (he.symm ▸ hzi)
  by_cases he' : k = j
  · exact main (he'.symm ▸ hzj)
  exact (hm.deg hk he he').trans (card_le_card (nbr_le _ _ subset_union_right))

omit [Fintype V] in
private lemma Trunk.next (h : Trunk G U D z) (hi : i ∈ U \ D) (he : G.Adj z i)
    (hu : ∀ j ∈ U \ D, G.Adj z j → j = i) :
    Trunk G U (insert i D) i := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hs := subset_insert i D
  have ht := insert_subset hi h.fixed.1
  have hz : 1 ≤ (nbr G D z).card := by simpa using h.degree _ h.mem
  have h₁ : ∀ j ∈ U \ insert i D, j ∈ U \ D := fun j hj =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,mt (@hs j) (mem_sdiff.mp hj).2⟩
  refine ⟨⟨ht,?_⟩,mem_insert_self _ _,?_,?_,?_⟩
  · intro f hfs hf
    have hh := h.fixed.2 f ((image_subset_image hs).trans hfs)
      (fun _ hv _ hw => hf _ (hs hv) _ (hs hw))
    have hfi : f i ∈ U \ D := mem_sdiff.mpr ⟨hfs (mem_image_of_mem _ (mem_insert_self _ _)),
      mt (mem_stable hh _).mpr hn⟩
    have he' := (hf _ (hs h.mem) _ (mem_insert_self _ _)).mp he
    rw [h.exit _ ((mem_stable hh _).mp h.mem) _ hfi he'] at he'
    rw [image_insert,hu _ hfi he',hh]
  · intro j hj k hk ha
    rcases mem_insert.mp hj with hj|hj
    · exact hj
    rw [h.exit _ hj _ (h₁ k hk) ha] at ha
    exact ((mem_sdiff.mp hk).2 (mem_insert.mpr (.inl (hu k (h₁ k hk) ha)))).elim
  · intro j hj
    by_cases hji : j = i
    · subst j
      have hk : 0 < (nbr G (insert i D) i).card :=
        card_pos.mpr ⟨z,mem_filter.mpr ⟨hs h.mem,he.symm⟩⟩
      simp only [if_true]; omega
    have hj' := (mem_insert.mp hj).resolve_left hji
    by_cases hjz : j = z
    · subst j
      have hle : nbr G D z ⊂ nbr G (insert i D) z :=
        ⟨nbr_le _ _ hs, fun hl => hn (mem_filter.mp
          (hl (mem_filter.mpr ⟨mem_insert_self _ _,he⟩))).1⟩
      have := card_lt_card hle
      omega
    have hh := h.degree j hj'
    rw [if_neg hjz,add_zero] at hh
    exact hh.trans ((card_le_card (nbr_le _ _ hs)).trans (Nat.le_add_right _ _))
  intro A ha hne
  by_contra! hc
  by_cases hh : ∃ j ∈ A, G.Adj i j
  · obtain ⟨j,hj,hij⟩ := hh
    have hb : insert i A ⊆ U \ D :=
      insert_subset (mem_sdiff.mpr ⟨hi,hn⟩) (fun _ hj => h₁ _ (ha hj))
    obtain ⟨k,hk,hs₀⟩ := h.sparse _ hb (insert_nonempty _ _)
    rw [union_insert,← insert_union] at hs₀
    rcases mem_insert.mp hk with rfl|hk
    · have h₂ := at_least_two (mem_union_left A (hs h.mem)) (mem_union_right (insert _ D) hj)
        (fun e => (mem_sdiff.mp (ha hj)).2 (e ▸ hs h.mem)) he.symm hij
      omega
    exact (hc k hk).not_ge hs₀
  obtain ⟨k,hk,hs₀⟩ := h.sparse _ (fun _ hj => h₁ _ (ha hj)) hne
  have hle : nbr G (insert i D ∪ A) k ⊆ nbr G (D ∪ A) k := by
    intro j hj
    obtain ⟨hj,hkj⟩ := mem_filter.mp hj
    rw [insert_union] at hj
    exact mem_filter.mpr ⟨(mem_insert.mp hj).resolve_left
      (fun e => hh ⟨_,hk,e ▸ hkj.symm⟩),hkj⟩
  exact (hc _ hk).not_ge ((card_le_card hle).trans hs₀)

end

/-! ## Splitting at a branch point -/

section

private def pane (D R : Finset V) (u x : V) := insert u (insert x (D ∪ R))

omit [Fintype V] in
private lemma pane_mem : i ∈ pane D A u x ↔ i = u ∨ i = x ∨ i ∈ D ∨ i ∈ A := by
  simp [pane]

omit [Fintype V] in
private lemma pane_sub (A : Finset V) (u x : V) : D ⊆ pane D A u x :=
  fun _ hi => pane_mem.mpr (.inr (.inr (.inl hi)))

private lemma Aligned.no_leaf_edge (h : Aligned G H σ U u x) (hi : i ∈ U) : ¬ G.Adj i u :=
  fun he => ((h.part _).mp hi).2 ((h.leaf _).mp he.symm)

private lemma Aligned.sound_pane (h : Aligned G H σ U u x) (k : Trunk G U D z)
    (hp : Piece G A (U \ D)) (hi : i ∈ A) (ha : G.Adj z i) :
    Sound G (pane D A u x) u := by
  have hu : u ∈ pane D A u x := pane_mem.mpr (.inl rfl)
  have hx : x ∈ pane D A u x := pane_mem.mpr (.inr (.inl rfl))
  have hw (v) (hv : v ∈ A) (w) (he : G.Adj v w) (hne : w ≠ x) : w ∈ D ∪ A := by
    have hw : w ∈ U := (h.part w).mpr ⟨fun e =>
      h.no_leaf_edge (mem_sdiff.mp (hp.1 hv)).1 (e ▸ he),hne⟩
    by_cases hh : w ∈ D
    · exact mem_union_left _ hh
    exact mem_union_right _ (hp.2 _ hv _ (mem_sdiff.mpr ⟨hw,hh⟩) he)
  have hn (v) (hv : v ∈ A) : 2 ≤ (nbr G (pane D A u x) v).card := by
    have hs : nbr G univ v ⊆ nbr G (pane D A u x) v := by
      intro w hw'
      have hw' := (mem_filter.mp hw').2
      refine mem_filter.mpr ⟨?_,hw'⟩
      by_cases he : w = x
      · exact he.symm ▸ hx
      exact mem_insert_of_mem (mem_insert_of_mem (hw v hv w hw' he))
    exact (h.thick v ((h.part _).mp (mem_sdiff.mp (hp.1 hv)).1).1).trans
      ((nbr_all _ _).ge.trans (card_le_card hs))
  refine ⟨hu,?_⟩
  intro v hv hvu
  rcases (pane_mem.mp hv).resolve_left hvu with hvx|hvd|hva
  · subst v
    obtain ⟨w,hw',hl⟩ := k.sparse _ hp.1 ⟨_,hi⟩
    have h₁ : G.Adj w x := by
      by_contra he
      have hs : nbr G (pane D A u x) w ⊆ nbr G (D ∪ A) w := by
        intro v hv
        have hv := (mem_filter.mp hv).2
        exact mem_filter.mpr ⟨hw w hw' v hv (fun e => he (e ▸ hv)),hv⟩
      have h₁ := hn w hw'
      have h₂ := card_le_card hs
      omega
    exact at_least_two hu (pane_mem.mpr (.inr (.inr (.inr hw'))))
      (Ne.symm ((h.part _).mp (mem_sdiff.mp (hp.1 hw')).1).1) h.leaf.edge.symm h₁.symm
  · have h₁ := k.degree _ hvd
    by_cases hh : v = z
    · subst v
      have hl : nbr G D z ⊂ nbr G (pane D A u x) z :=
        ⟨nbr_le _ _ (pane_sub _ _ _),fun hs => (mem_sdiff.mp (hp.1 hi)).2 (mem_filter.mp
          (hs (mem_filter.mpr ⟨pane_mem.mpr (.inr (.inr (.inr hi))),ha⟩))).1⟩
      have := card_lt_card hl
      simp only [if_true] at h₁
      omega
    rw [if_neg hh,add_zero] at h₁
    exact h₁.trans (card_le_card (nbr_le _ _ (pane_sub _ _ _)))
  exact hn _ hva

private lemma Aligned.fork (h : Aligned G H σ U u x) (k : Trunk G U D z)
    (hi : i ∈ U \ D) (hj : j ∈ U \ D) (hne : i ≠ j)
    (ha : G.Adj z i) (hb : G.Adj z j) : Nonempty (G ≃g H) := by
  obtain ⟨A,hi',hl,hp⟩ := component_at G hi
  let B := (U \ D) \ A
  have hj' : j ∈ B := mem_sdiff.mpr ⟨hj,fun hh =>
    hne (k.separate hl hp.1 hi' hh ha hb)⟩
  have hq : Piece G B (U \ D) :=
    ⟨sdiff_subset,fun _ hv _ hw he => mem_sdiff.mpr
      ⟨hw,fun hh => (mem_sdiff.mp hv).2 (hp.2 _ hh _ (mem_sdiff.mp hv).1 he.symm)⟩⟩
  have h₁ (v) (hv : v ∈ U \ D) (S : Finset V) : v ∈ pane D S u x ↔ v ∈ S := by
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    obtain ⟨h₁,h₂⟩ := (h.part _).mp hv
    simp [pane_mem,h₁,h₂,hn]
  have h₂ (v) (hv : v ∉ pane D A u x) : v ∈ B := by
    rw [pane_mem] at hv
    push Not at hv
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(h.part _).mpr ⟨hv.1,hv.2.1⟩,hv.2.2.1⟩,hv.2.2.2⟩
  have h₃ (v) (hv : v ∉ pane D B u x) : v ∈ A := by
    rw [pane_mem] at hv
    push Not at hv
    by_contra hh
    exact hv.2.2.2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(h.part _).mpr ⟨hv.1,hv.2.1⟩,
      hv.2.2.1⟩,hh⟩)
  refine h.two_panels k.fixed k.exit k.mem (h.sound_pane k hp hi' ha) (h.sound_pane k hq hj' hb)
    (by simp [pane_mem]) (by simp [pane_mem]) ?_ ?_ ?_ (pane_sub _ _ _) (pane_sub _ _ _) ?_ ?_
    ⟨i,hi,(h₁ i hi A).mpr hi',ha⟩ ⟨j,hj,(h₁ j hj B).mpr hj',hb⟩
  · intro he
    exact (mem_sdiff.mp hj').2 ((h₁ j hj A).mp (by rw [he]; simp))
  · intro he
    exact (mem_sdiff.mp ((h₁ i hi B).mp (by rw [he]; simp))).2 hi'
  · apply eq_univ_of_forall
    intro v
    by_cases hv : v ∈ pane D A u x
    · exact mem_union_left _ hv
    exact mem_union_right _ ((h₁ v (hq.1 (h₂ v hv)) B).mpr (h₂ v hv))
  · intro v hv hv'
    rw [pane_mem] at hv
    have hn : v ∉ A := by
      intro hh
      exact (mem_sdiff.mp ((h₁ _ (hp.1 hh) B).mp hv')).2 hh
    tauto
  intro v w hvw
  by_contra! hn
  by_cases hv : v ∈ pane D A u x
  · have hw := h₂ w (hn.1 hv)
    have hv' := h₃ v (fun h => hn.2 h ((h₁ _ (hq.1 hw) B).mpr hw))
    exact (mem_sdiff.mp hw).2 (hp.2 _ hv' _ (hq.1 hw) hvw)
  have hv' := h₂ _ hv
  have hw := h₃ _ (hn.2 ((h₁ _ (hq.1 hv') B).mpr hv'))
  exact (mem_sdiff.mp hv').2 (hp.2 _ hw _ (hq.1 hv') hvw.symm)

end

/-! ## Recognizing the last vertex with degree at least three -/

section

private lemma MatchDeck.point_copy (hd : MatchDeck G H σ) (hs : Sound G A u)
    (hu : (G.neighborSet u).ncard = 1) (ha : A ≠ univ) :
    ∃ f, CopyPart G A H f ∧ f u = σ u := by
  have h := hd.marked ha hs hu
  by_contra! hn
  have hz : tally (pointed (CopyPart G A H) u (σ u)) = 0 :=
    Finset.sum_eq_zero (fun f _ => if_neg (fun h => hn f h.1 h.2))
  have hp : 0 < tally (pointed (CopyPart G A G) u u) := by
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl V,mem_univ _,?_⟩
    rw [if_pos]
    · exact Nat.zero_lt_one
    exact ⟨fun _ _ _ _ => Iff.rfl,rfl⟩
  rw [h,hz] at hp
  omega

private lemma Aligned.low (h : Aligned G H σ U u x) (hi : i ∈ U)
    (h₂ : (G.neighborSet i).ncard ≤ 2) (ha : G.Adj x i) : H.Adj x i := by
  by_contra hn
  have h₁ := degree_out G i x
  rw [if_pos ha.symm,h.agree.base.degree (mem_erase.mpr ⟨((h.part i).mp hi).2,mem_univ _⟩)] at h₁
  have h₃ := degree_out H i x
  rw [if_neg (mt SimpleGraph.Adj.symm hn)] at h₃
  have := h.two hi
  change (nbr H (univ.erase x) i).card + 1 = _ at h₁
  omega

private lemma Aligned.endmark (h : Aligned G H σ U u x) (k : Trunk G U D z)
    (hs : D ≠ U) (hd : (nbr G D z).card ≤ 1) (hx : G.Adj z x)
    (hlo : ∀ i ∈ U \ D, (G.neighborSet i).ncard ≤ 2) : Nonempty (G ≃g H) := by
  let A := insert u (insert x D)
  have hu : u ∈ A := mem_insert_self _ _
  have hxa : x ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hda : D ⊆ A := (subset_insert _ _).trans (subset_insert _ _)
  have hsu (i : V) : i ∉ A ↔ i ∈ U \ D := by
    simp only [A,mem_insert,mem_sdiff,h.part]
    tauto
  have ha : A ≠ univ := by
    intro he
    apply hs
    refine Finset.Subset.antisymm k.fixed.1 ?_
    intro i hi
    by_contra hn
    exact (hsu i).mpr (mem_sdiff.mpr ⟨hi,hn⟩) (by rw [he]; simp)
  have hsnd : Sound G A u := by
    refine ⟨hu,?_⟩
    intro i hi hne
    rcases mem_insert.mp ((mem_insert.mp hi).resolve_left hne) with hix|hi'
    · subst i
      exact at_least_two hu (hda k.mem) (Ne.symm ((h.part _).mp (k.fixed.1 k.mem)).1)
        h.leaf.edge.symm hx.symm
    have ht := k.degree _ hi'
    by_cases hh : i = z
    · subst i
      have hlt : nbr G D z ⊂ nbr G A z :=
        ⟨nbr_le _ _ hda,fun he => ((h.part _).mp (k.fixed.1
          (mem_filter.mp (he (mem_filter.mpr ⟨hxa,hx⟩))).1)).2 rfl⟩
      have := card_lt_card hlt
      simp only [if_true] at ht
      omega
    rw [if_neg hh,add_zero] at ht
    exact ht.trans (card_le_card (nbr_le _ _ hda))
  obtain ⟨f,hf,hfu⟩ := h.deck.point_copy hsnd h.leaf.deg ha
  have hfx := h.parent hu hxa hf hfu
  have hh := h.fixed k.fixed hda hf hfu hfx
  have h₁ : Moves G D G D f :=
    ⟨mem_stable hh,fun _ hi _ hj =>
      (hf _ (hda hi) _ (hda hj)).trans (h.shape
        (k.fixed.1 ((mem_stable hh _).mp hi)) (k.fixed.1 ((mem_stable hh _).mp hj))).symm⟩
  have hfz : f z = z := by
    have ht := k.degree _ ((h₁.mem _).mp k.mem)
    rw [← h₁.degree k.mem] at ht
    split at ht
    · assumption
    omega
  refine h.deck.paste (g := Equiv.refl V) hf
    (fun _ hi _ hj => (h.shape (mem_sdiff.mp ((hsu _).mp hi)).1
      (mem_sdiff.mp ((hsu _).mp hj)).1).mp) ?_ ?_
  · intro i hi j hj he
    have hh₁ : f i ∈ A := by
      rcases mem_insert.mp hi with hi|hi
      · rw [hi,hfu,h.at_u]; exact hu
      rcases mem_insert.mp hi with hi|hi
      · rw [hi,hfx]; exact hxa
      exact hda ((h₁.mem _).mp hi)
    change f i = j at he
    exact hj (he ▸ hh₁)
  intro i hi j hj he
  have hj' := (hsu _).mp hj
  obtain ⟨hju,_⟩ := mem_sdiff.mp hj'
  rcases mem_insert.mp hi with hi|hi
  · subst i
    exact (h.no_leaf_edge hju he.symm).elim
  rcases mem_insert.mp hi with hi|hi
  · rw [hi] at he ⊢
    rw [hfx]
    exact h.low hju (hlo _ hj') he
  rw [k.exit _ hi _ hj' he,hfz]
  have he' := (h.shape (k.fixed.1 hi) hju).mp he
  rwa [k.exit _ hi _ hj' he] at he'

end

section

private lemma Aligned.one_exit (h : Aligned G H σ U u x) (k : Trunk G U D z)
    (hn : ¬ Nonempty (G ≃g H)) (hi : i ∈ U \ D) (he : G.Adj z i) :
    ∀ j ∈ U \ D, G.Adj z j → j = i := by
  intro j hj hj'
  by_contra hne
  exact hn (h.fork k hj hi hne hj' he)

private lemma Aligned.last_trunk (h : Aligned G H σ U u x) (k : Trunk G U D z)
    (hd : (nbr G D z).card ≤ 1) (hz : 3 ≤ (G.neighborSet z).ncard)
    (hlo : ∀ i ∈ U \ D, (G.neighborSet i).ncard ≤ 2) : Nonempty (G ≃g H) := by
  by_contra hn
  have h₁ (j) (hj : G.Adj z j) (hne : j ≠ x) : j ∈ U := (h.part _).mpr
    ⟨fun e => h.no_leaf_edge (k.fixed.1 k.mem) (e ▸ hj),hne⟩
  have h₂ : (nbr G (U \ D) z).card ≤ 1 := card_le_one_iff.mpr fun hi hj =>
    h.one_exit k hn (mem_filter.mp hj).1 (mem_filter.mp hj).2 _ (mem_filter.mp hi).1
      (mem_filter.mp hi).2
  have h₃ : (nbr G (univ.erase x) z).card ≤
      (nbr G D z).card + (nbr G (U \ D) z).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro j hj
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    by_cases hh : j ∈ D
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,ha⟩)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨h₁ _ ha (mem_erase.mp hj).1,hh⟩,ha⟩)
  have h₄ := degree_out G z x
  have hxz : G.Adj z x := by
    by_contra hv
    rw [if_neg hv] at h₄
    omega
  refine hn (h.endmark k ?_ hd hxz hlo)
  intro hdu
  have he : (nbr G (U \ D) z).card = 0 := by simp [hdu,nbr]
  rw [he] at h₃
  rw [if_pos hxz] at h₄
  omega

/-- A single exit from a fixed part cannot lead to a vertex with degree
at least three. Enlarge the fixed part as long as such a vertex remains. -/
private lemma Aligned.outer_low (h : Aligned G H σ U u x) (hl : Linked G U)
    (k : Trunk G U D z) (hn : ¬ Nonempty (G ≃g H)) :
    ∀ i ∈ U \ D, (G.neighborSet i).ncard ≤ 2 := by
  by_contra! he
  let L := U.powerset.filter fun A => (∃ v, Trunk G U A v) ∧
    ∃ w ∈ U \ A, 2 < (G.neighborSet w).ncard
  have hne : L.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr k.fixed.1,⟨_,k⟩,he⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image L Finset.card hne
  obtain ⟨_,⟨v,ht⟩,w,hw,hw'⟩ := mem_filter.mp ha
  obtain ⟨j,hj,i,hi,hi',hji⟩ :=
    hl.out ht.fixed.1 ht.mem (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
  have huv := mem_sdiff.mpr ⟨hi,hi'⟩
  rw [ht.exit _ hj _ huv hji] at hji
  have ht' := ht.next huv hji (h.one_exit ht hn huv hji)
  have hlo : ∀ l ∈ U \ insert i A, (G.neighborSet l).ncard ≤ 2 := by
    intro l hl'
    by_contra! hall
    have hle := hm _ (mem_filter.mpr ⟨mem_powerset.mpr ht'.fixed.1,⟨_,ht'⟩,l,hl',hall⟩)
    rw [card_insert_of_notMem hi'] at hle
    omega
  have hwi : w = i := by
    by_contra he'
    exact hw'.not_ge (hlo w (mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,
      fun h => (mem_sdiff.mp hw).2 ((mem_insert.mp h).resolve_left he')⟩))
  have hdeg : (nbr G (insert i A) i).card ≤ 1 := by
    have hs : ({i} : Finset V) ⊆ U \ A := singleton_subset_iff.mpr huv
    obtain ⟨l,hl',hh⟩ := ht.sparse _ hs (singleton_nonempty _)
    rw [mem_singleton.mp hl',union_singleton] at hh
    exact hh
  exact hn (h.last_trunk ht' hdeg (hwi ▸ hw') hlo)

omit [Fintype V] in
private lemma maximal_trunk (hd : Thick G D) (hs : D ⊆ U)
    (hm : ∀ A ⊆ U, Thick G A → A ⊆ D) (hz : z ∈ D) (he : ExitAt G U D z) :
    Trunk G U D z := by
  refine ⟨⟨hs,?_⟩,hz,he,fun _ hi => (hd _ hi).trans (Nat.le_add_right _ _),?_⟩
  · intro f hf he'
    have hle := hm _ hf (he'.image.thick (Finset.Subset.refl _) hd)
    exact eq_of_subset_of_card_le hle (card_image_of_injective _ f.injective).ge
  intro A ha hne
  by_contra! hn
  have ht : Thick G (D ∪ A) := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hd _ hi).trans (card_le_card (nbr_le _ _ subset_union_left))
    exact hn _ hi
  obtain ⟨i,hi⟩ := hne
  exact (mem_sdiff.mp (ha hi)).2
    (hm _ (union_subset hs (ha.trans sdiff_subset)) ht (mem_union_right _ hi))

end

/-! ## Recognizing a four-cycle through the deleted vertex -/

section

private lemma MatchDeck.through (hd : MatchDeck G H σ) (hs : A ≠ univ) (hi : i ∈ A) :
    ∃ f, CopyPart G A H f ∧ ∃ j ∈ A, f j = σ i := by
  have ht := hd.raw hs (fun _ _ => copy_iff G)
  have ho := hd.avoiding A i (fun _ _ => copy_iff G)
  by_contra! hn
  have he : (fun f => CopyPart G A H f ∧ Omit A (σ i) f) = CopyPart G A H := by
    funext f
    exact propext ⟨And.left, fun hp => ⟨hp,hn f hp⟩⟩
  rw [he,← ht] at ho
  apply ho.not_lt
  unfold tally
  apply Finset.sum_lt_sum
  · intro f _
    split_ifs <;> first | omega | tauto
  refine ⟨Equiv.refl V,mem_univ _,?_⟩
  rw [if_neg (fun h => h.2 i hi rfl),if_pos (show CopyPart G A G (Equiv.refl V) from
    fun _ _ _ _ => Iff.rfl)]
  exact Nat.zero_lt_one

private def Square (G : SimpleGraph V) (i : V) :=
  ∃ a b c, a ≠ c ∧ i ≠ b ∧ G.Adj i a ∧ G.Adj i c ∧ G.Adj b a ∧ G.Adj b c

private theorem MatchDeck.square (hd : MatchDeck G H σ) (hn : 5 ≤ Fintype.card V)
    (hi : Square G i) : Square H (σ i) := by
  obtain ⟨a,b,c,hac,hib,h₁,h₂,h₃,h₄⟩ := hi
  let A : Finset V := {i,a,b,c}
  have hs : A ≠ univ := by
    intro he
    have hle : A.card ≤ 4 := calc
      A.card ≤ ({a,b,c} : Finset V).card + 1 := card_insert_le _ _
      _ ≤ ({b,c} : Finset V).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) _
      _ ≤ ({c} : Finset V).card + 1 + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _
      _ = 4 := by simp
    rw [he,card_univ] at hle
    omega
  have hi : i ∈ A := by simp [A]
  have ha : a ∈ A := by simp [A]
  have hb : b ∈ A := by simp [A]
  have hc : c ∈ A := by simp [A]
  obtain ⟨f,hf,v,hv,he⟩ := hd.through hs hi
  rw [← he]
  have h₁' := (hf _ hi _ ha).mp h₁
  have h₂' := (hf _ hi _ hc).mp h₂
  have h₃' := (hf _ hb _ ha).mp h₃
  have h₄' := (hf _ hb _ hc).mp h₄
  have h₅ := f.injective.ne hac
  have h₆ := f.injective.ne hib
  simp only [A,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,h₅,h₆,h₁',h₂',h₃',h₄'⟩
  · exact ⟨_,_,_,h₆,h₅,h₁'.symm,h₃'.symm,h₂'.symm,h₄'.symm⟩
  · exact ⟨_,_,_,h₅,h₆.symm,h₃',h₄',h₁',h₂'⟩
  exact ⟨_,_,_,h₆,h₅.symm,h₂'.symm,h₄'.symm,h₁'.symm,h₃'.symm⟩

private lemma choose_two (hi : (G.neighborSet i).ncard = 2) (hx : G.Adj i x)
    (hy : G.Adj i y) (hxy : x ≠ y) (hj : G.Adj i j) : j = x ∨ j = y := by
  have hs : ({x,y} : Finset V) ⊆ nbr G univ i := insert_subset
    (mem_filter.mpr ⟨mem_univ _,hx⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hy⟩))
  have h := eq_of_subset_of_card_le hs (by rw [nbr_all,hi,card_pair hxy])
  have hm : j ∈ ({x,y} : Finset V) := h.symm ▸ (mem_filter.mpr ⟨mem_univ _,hj⟩ : j ∈ nbr G univ i)
  simpa only [mem_insert,mem_singleton] using hm

private lemma Square.close (h : Square G j) (hj : (G.neighborSet j).ncard = 2)
    (hi : (G.neighborSet i).ncard = 2) (hji : G.Adj j i) (hix : G.Adj i x)
    (hx : j ≠ x) (hjy : G.Adj j y) : G.Adj x y := by
  obtain ⟨a,b,c,hac,hjb,h₁,h₂,h₃,h₄⟩ := h
  have h' (k) (hk : G.Adj j k) : G.Adj b k := by
    rcases choose_two hj h₁ h₂ hac hk with rfl|rfl
    · exact h₃
    exact h₄
  have he := (choose_two hi hji.symm hix hx (h' i hji).symm).resolve_left hjb.symm
  exact he ▸ h' y hjy

private lemma card_other {d : ℕ} (ha : Agree G H univ j) (hi : i ≠ j)
    (hd : (G.neighborSet i).ncard = d + 1) (he : G.Adj j i)
    (hh : d + 1 ≤ (H.neighborSet i).ncard) : H.Adj j i := by
  by_contra hn
  have h₁ := degree_out G i j
  have h₂ := degree_out H i j
  rw [if_pos he.symm,hd,ha.base.degree (mem_erase.mpr ⟨hi,mem_univ _⟩)] at h₁
  rw [if_neg (mt SimpleGraph.Adj.symm hn)] at h₂
  change (nbr H (univ.erase j) i).card + 1 = d + 1 at h₁
  omega

end

/-! ## Interchanging leaves in a card -/

section

private lemma agree_low (ha : Agree G H univ j) (hi : i ≠ j)
    (hd : (G.neighborSet i).ncard = 1) (hh : 2 ≤ (H.neighborSet i).ncard) :
    H.Adj j i := by
  by_contra hn
  have h₁ := degree_out G i j
  have h₂ := degree_out H i j
  rw [hd,ha.base.degree (mem_erase.mpr ⟨hi,mem_univ _⟩)] at h₁
  rw [if_neg (mt SimpleGraph.Adj.symm hn)] at h₂
  change (nbr H (univ.erase j) i).card + _ = 1 at h₁
  omega

private lemma twin_swap (hu : LeafAt G u x)
    (hj' : j ≠ u) (hy : y ≠ j) (hy' : G.Adj y x)
    (ht : ∀ k, k ≠ j → G.Adj y k → k = x) (ha : Agree G H univ j)
    (i) (hi : i ≠ j) (l) (hl : l ≠ j) (hil : G.Adj i l) :
    H.Adj (Equiv.swap u y i) (Equiv.swap u y l) := by
  have h₀ := Equiv.swap_apply_of_ne_of_ne hj' hy.symm
  have h₁ := Equiv.swap_apply_of_ne_of_ne (Ne.symm hu.ne) hy'.ne'
  refine (ha _ (mem_univ _) (by rw [← h₀]; exact (Equiv.swap u y).injective.ne hi)
    _ (mem_univ _) (by rw [← h₀]; exact (Equiv.swap u y).injective.ne hl)).mp ?_
  by_cases e : i = u
  · subst i
    rw [(hu _).mp hil,h₁,Equiv.swap_apply_left]
    exact hy'
  by_cases e' : i = y
  · subst i
    rw [ht _ hl hil,h₁,Equiv.swap_apply_right]
    exact hu.edge
  rw [Equiv.swap_apply_of_ne_of_ne e e']
  by_cases e : l = u
  · subst l
    rw [(hu _).mp hil.symm,Equiv.swap_apply_left]
    exact hy'.symm
  by_cases e' : l = y
  · subst l
    rw [ht _ hi hil.symm,Equiv.swap_apply_right]
    exact hu.edge.symm
  rwa [Equiv.swap_apply_of_ne_of_ne e e']

private lemma MatchDeck.at_twin (hd : MatchDeck G H σ) (hn : 5 ≤ Fintype.card V)
    (hu : LeafAt G u x) (ht : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (ha : Agree G H univ j) (he : σ j = j)
    (hj : (G.neighborSet j).ncard = 2) (hj' : j ≠ x)
    (hv : ∀ l, G.Adj j l → (G.neighborSet l).ncard = 2)
    (hji : G.Adj j i) (hix : G.Adj i x) : Nonempty (G ≃g H) := by
  have hju : j ≠ u := by
    intro h
    have := hu.deg
    rw [h] at hj
    omega
  have huj : ¬ G.Adj j u := fun h => hj' ((hu _).mp h.symm)
  have hi := hv _ hji
  have hui : u ≠ i := fun he => huj (he.symm ▸ hji)
  have hsj : σ u ≠ j := by rw [← he]; exact σ.injective.ne hju.symm
  have h₂ (a : V) (h : a ≠ σ u) : 2 ≤ (H.neighborSet a).ncard := by
    have hh := ht (σ.symm a) (by rw [Ne,Equiv.symm_apply_eq]; exact h)
    rwa [hd.1,σ.apply_symm_apply] at hh
  have hk (a : V) (h : G.Adj j a) (h' : a ≠ σ u) : H.Adj j a :=
    card_other (d := 1) ha h.ne' (hv _ h) h (h₂ _ h')
  have hnew (h : u ≠ σ u) : H.Adj j u := agree_low ha hju.symm hu.deg (h₂ _ h)
  have hnear : σ u = u ∨ G.Adj j (σ u) ∧ G.Adj (σ u) x := by
    by_cases he' : σ u = u
    · exact .inl he'
    have hvj := agree_low ha.symm hsj ((hd.1 u).symm.trans hu.deg) (ht _ he')
    refine .inr ⟨hvj,?_⟩
    by_cases he'' : σ u = i
    · rwa [he'']
    have h₁ : Square H j := ⟨u,x,i,hui,hj',hnew (Ne.symm he'),hk _ hji (Ne.symm he''),
      (ha _ (mem_univ _) hj'.symm _ (mem_univ _) hju.symm).mp hu.edge.symm,
      (ha _ (mem_univ _) hj'.symm _ (mem_univ _) hji.ne').mp hix.symm⟩
    have hsq := hd.symm.square hn h₁
    rw [σ.symm_apply_eq.mpr he.symm] at hsq
    exact (hsq.close hj hi hji hix hj' hvj).symm
  have hsx : G.Adj (σ u) x := hnear.elim (fun h => h.symm ▸ hu.edge) And.right
  have hone (k) (hn : k ≠ j) (ha : G.Adj (σ u) k) : k = x := by
    rcases hnear with h|h
    · rw [h] at ha
      exact (hu k).mp ha
    exact (choose_two (hv _ h.1) h.1.symm h.2 hj' ha).resolve_left hn
  have hsend (k) (hk' : G.Adj j k) : H.Adj j (Equiv.swap u (σ u) k) := by
    have hk₁ : k ≠ u := fun e => huj (e ▸ hk')
    by_cases e : k = σ u
    · rw [e,Equiv.swap_apply_right]
      exact hnew (fun he => hk₁ (e.trans he.symm))
    rw [Equiv.swap_apply_of_ne_of_ne hk₁ e]
    exact hk _ hk' e
  apply hd.iso_of_edges (Equiv.swap u (σ u))
  intro a b hab
  by_cases h : a = j
  · subst a
    rw [Equiv.swap_apply_of_ne_of_ne hju hsj.symm]
    exact hsend _ hab
  by_cases h' : b = j
  · subst b
    rw [Equiv.swap_apply_of_ne_of_ne hju hsj.symm]
    exact (hsend _ hab.symm).symm
  exact twin_swap hu hju hsj hsx hone ha a h b h' hab

private theorem MatchDeck.short_chain (hd : MatchDeck G H σ) (hn : 5 ≤ Fintype.card V)
    (hu : LeafAt G u x) (ht : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (hj : (G.neighborSet j).ncard = 2) (hj' : j ≠ x)
    (hv : ∀ l, G.Adj j l → (G.neighborSet l).ncard = 2)
    (hji : G.Adj j i) (hix : G.Adj i x) : Nonempty (G ≃g H) := by
  obtain ⟨K,τ,⟨e⟩,hd',he,ha⟩ := hd.normalize j
  obtain ⟨f⟩ := hd'.at_twin hn hu ht ha he hj hj' hv hji hix
  exact ⟨f.trans e⟩

end

/-! ## Tree sizes in each orbit -/

section

variable {p q : V → V} {r s : V → T}

omit [Fintype V] in
private lemma Site.transitive (h : Site G C x y) (h' : Site G C y z) : Site G C x z := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,he'⟩ := h'
  exact ⟨_,hf.thenMove hg,by rw [Equiv.trans_apply,he,he']⟩

omit [Fintype V] in
private lemma Exchange.steps (h : Exchange G C r H D s)
    (h₁ : Lowers G C r H D s) (h₂ : Lowers H D s G C r)
    (hm : Many C r) (hn : Many D s) (hx : x ∈ C)
    (a : T) (ht : Trim (r x) a) : ∃ y ∈ C, Site G C x y ∧ r y = a := by
  obtain ⟨y,hy,_,hey,f,hf,he,he',he''⟩ := h _ hx _ ht
  exact ⟨_,hy,swap_site h₁ h₂ hm hn hx hy hf (by rwa [hey]) he he' he'',hey⟩

omit [Fintype V] in
private lemma Exchange.chain (h : Exchange G C r H D s)
    (h₁ : Lowers G C r H D s) (h₂ : Lowers H D s G C r)
    (hm : Many C r) (hn : Many D s) (hx : x ∈ C) {n : ℕ}
    (hp : 1 ≤ n) (hn' : n ≤ mass (r x)) : ∃ y ∈ C, Site G C x y ∧ mass (r y) = n := by
  suffices ∀ m : ℕ, ∀ i ∈ C, mass (r i) = m → n ≤ m →
      ∃ j ∈ C, Site G C i j ∧ mass (r j) = n from this _ x hx rfl hn'
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro i hi he hle
    by_cases hh : n = m + 1
    · exact ⟨i,hi,⟨Equiv.refl _,reflexive _ _,rfl⟩,he.trans hh.symm⟩
    have hne : r i ≠ tip := by
      intro hk
      rw [hk,mass_tip] at he
      omega
    obtain ⟨a,ha⟩ := exists_trim hne
    obtain ⟨j,hj,hs,hj'⟩ := h.steps h₁ h₂ hm hn hi a ha
    obtain ⟨k,hk,hk',e⟩ := ih j hj (by rw [hj']; have := ha.order; omega) (by omega)
    exact ⟨k,hk,hs.transitive hk',e⟩

private lemma Crown.levels (g : Crown G univ C p r) (k : Crown H univ D q s)
    (h : MatchDeck G H σ) (he : Exchange G C r H D s)
    (hm : Many C r) (hn : Many D s) :
    let M := C.filter fun x => ∃ v ∉ C, G.Adj x v
    let Γ := univ.filter fun f : V ≃ V => (∀ i, i ∈ C ↔ f i ∈ C) ∧
       ∀ i ∈ C, ∀ j ∈ C, G.Adj i j ↔ G.Adj (f i) (f j)
    ∀ x ∈ M, ∃ f ∈ Γ, ∃ u ∉ C, (∀ i, G.Adj u i ↔ i = f x) ∧
      (∀ v ∉ C, G.Adj (f x) v → v = u) := by
  intro M Γ x hx
  obtain ⟨hx,hx'⟩ := occ_mem.mp (g.active_eq ▸ hx : x ∈ occupied C r)
  obtain ⟨y,hy,⟨f,hf,hfy⟩,he'⟩ := he.chain (h.lowers g k) (h.symm.lowers k g)
    hm hn hx (n := 2) (by decide) (mass_gt hx')
  obtain ⟨u,hu,_,ht,hcell⟩ := g.pair hy (mass_two he')
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,hf.mem,hf.adj⟩,u,hu,by rw [hfy]; exact ht,?_⟩
  rw [hfy]
  intro v hv ha
  have hh := g.locality (mem_univ _) hv (mem_univ _) ha.symm
  rw [g.fix _ hy] at hh
  have hi : v ∈ cell univ p y := in_cell.mpr ⟨mem_univ _,hh.symm⟩
  rw [hcell,mem_insert,mem_singleton] at hi
  exact hi.resolve_left (fun e => hv (e.symm ▸ hy))

end

/-! ## The length bound when there is a single point of attachment -/

section

private lemma Aligned.out_link (h : Aligned G H σ U u x) (hl : Linked G U)
    (k : Trunk G U D z) (hn : ¬ Nonempty (G ≃g H)) : Linked G (U \ D) := by
  intro P i hi hp hs j hj
  obtain ⟨A,hi',hA,hp'⟩ := component_at G hi
  obtain ⟨B,hj',hB,hq⟩ := component_at G hj
  have step (T : Finset V) (ht : Piece G T (U \ D)) (ht' : T.Nonempty) :
      ∃ v ∈ T, G.Adj z v := by
    obtain ⟨a,ha⟩ := ht'
    obtain ⟨v,hv,w,hw,hw',he⟩ := hl.out (ht.1.trans sdiff_subset) ha (k.fixed.1 k.mem)
      (fun hz => (mem_sdiff.mp (ht.1 hz)).2 k.mem)
    have hh : w ∈ D := by
      by_contra h'
      exact hw' (ht.2 _ hv _ (mem_sdiff.mpr ⟨hw,h'⟩) he)
    exact ⟨v,hv,k.exit _ hh _ (ht.1 hv) he.symm ▸ he.symm⟩
  obtain ⟨a,ha,ha'⟩ := step A hp' ⟨_,hi'⟩
  obtain ⟨b,hb,hb'⟩ := step B hq ⟨_,hj'⟩
  have e := h.one_exit k hn (hq.1 hb) hb' a (hp'.1 ha) ha'
  subst b
  have hj₁ := hB.within hp' hq.1 hb ha hj'
  exact hA P i hi' hp (fun _ hi _ hj => hs _ (hp'.1 hi) _ (hp'.1 hj)) j hj₁

private lemma Aligned.last_edge (h : Aligned G H σ U u x) (k : Trunk G U D z) (hne : (U \ D).Nonempty) :
    ∃ i ∈ U \ D, G.Adj i x ∧ (nbr G U i).card ≤ 1 := by
  obtain ⟨i,hi,hsmall⟩ := k.sparse _ (Finset.Subset.refl _) hne
  have he : D ∪ (U \ D) = U := by
    ext v
    rw [mem_union,mem_sdiff]
    exact ⟨fun hh => hh.elim (@k.fixed.1 v) And.left,fun hv => or_iff_not_imp_left.mpr
      (fun hh => ⟨hv,hh⟩)⟩
  rw [he] at hsmall
  refine ⟨i,hi,?_,hsmall⟩
  by_contra hv
  have hi' := (mem_sdiff.mp hi).1
  have hs : nbr G univ i ⊆ nbr G U i := by
    intro v h₁
    have h₂ := (mem_filter.mp h₁).2
    exact mem_filter.mpr ⟨(h.part _).mpr
      ⟨fun e => h.no_leaf_edge hi' (e ▸ h₂),fun e => hv (e ▸ h₂)⟩,h₂⟩
  have := card_le_card hs
  rw [nbr_all] at this
  have := h.thick i ((h.part _).mp hi').1
  omega

private lemma Aligned.short (h : Aligned G H σ U u x) (hl : Linked G U)
    (k : Trunk G U D z) (hn : ¬ Nonempty (G ≃g H)) (hV : 5 ≤ Fintype.card V) :
    (U \ D).card ≤ 2 ∧ ∀ i ∈ U \ D, (G.neighborSet i).ncard = 2 := by
  have htwo (i) (hi : i ∈ U \ D) : (G.neighborSet i).ncard = 2 :=
    le_antisymm (h.outer_low hl k hn _ hi) (h.thick i ((h.part _).mp (mem_sdiff.mp hi).1).1)
  refine ⟨?_,htwo⟩
  by_contra! hbig
  have hr := h.out_link hl k hn
  obtain ⟨i,hi,hix,hsmall⟩ := h.last_edge k (card_pos.mp (by omega))
  have hw : ∃ w ∈ U \ D, w ≠ i := by
    by_contra! he
    have hle := card_le_card (show U \ D ⊆ {i} from fun _ hv => mem_singleton.mpr (he _ hv))
    rw [card_singleton] at hle
    omega
  obtain ⟨w,hw,hwi⟩ := hw
  obtain ⟨i',he,j,hj,_,hij⟩ := hr.out (singleton_subset_iff.mpr hi) (mem_singleton_self _)
    hw (mt mem_singleton.mp hwi)
  rw [mem_singleton.mp he] at hij
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ U \ D, w ∉ ({i,j} : Finset V) := by
    by_contra! he
    have hle := card_le_card (show U \ D ⊆ {i,j} from fun _ hv => he _ hv)
    rw [card_pair hij.ne] at hle
    omega
  obtain ⟨a,ha,b,hb,hb',hab⟩ := hr.out (insert_subset hi (singleton_subset_iff.mpr hj))
    (mem_insert_self _ _) hw hw'
  simp only [mem_insert,mem_singleton] at ha hb'
  have haj : a = j := ha.resolve_left (by
    intro ea
    subst a
    exact hb' (.inr (card_le_one_iff.mp hsmall
      (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,hab⟩)
      (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hij⟩))))
  subst a
  apply hn
  apply h.deck.short_chain hV h.leaf h.thick (htwo j hj)
    ((h.part j).mp (mem_sdiff.mp hj).1).2 _ hij.symm hix
  intro a ha
  rcases choose_two (htwo j hj) hij.symm hab (fun e => hb' (.inl e.symm)) ha with e|e
  · exact e.symm ▸ htwo i hi
  exact e.symm ▸ htwo b hb

end

end

/-! ## An obstruction to three attachments at a cycle -/

section

open Finset
variable {V : Type} {G : SimpleGraph V} {S A B C T L : Finset V} {a b c i j x : V}

private def Door (G : SimpleGraph V) (L : Finset V) (a : V) := ∃ i ∈ L, G.Adj i a

private lemma four_parts (ha : Linked G A) (hb : Linked G B) (hc : Linked G C)
    (h₁ : Disjoint A B) (h₂ : Disjoint A C) (h₃ : Disjoint B C)
    (h₇ : Disjoint L A) (h₈ : Disjoint L B) (h₉ : Disjoint L C)
    (he₁ : Contact G A B) (he₂ : Contact G A C) (he₃ : Contact G B C)
    (ha' : a ∈ A) (hb' : b ∈ B) (hc' : c ∈ C)
    (hd : Linked G L) (hxa : Door G L a) (hxb : Door G L b) (hxc : Door G L c) :
    HasK4Minor G := by
  obtain ⟨x,hx,hxa⟩ := hxa
  obtain ⟨y,hy,hxb⟩ := hxb
  obtain ⟨z,hz,hxc⟩ := hxc
  have he₄ : Contact G L A := ⟨x,hx,a,ha',hxa⟩
  have he₅ : Contact G L B := ⟨y,hy,b,hb',hxb⟩
  have he₆ : Contact G L C := ⟨z,hz,c,hc',hxc⟩
  let F : Fin 4 → Finset V := ![L,A,B,C]
  have hdis (i j : Fin 4) (hij : i ≠ j) : Disjoint (F i) (F j) := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals first | exact h₁ | exact h₂ | exact h₃ | exact h₇ | exact h₈ | exact h₉ |
      exact h₁.symm | exact h₂.symm | exact h₃.symm | exact h₇.symm | exact h₈.symm | exact h₉.symm
  have hedge (i j : Fin 4) (hij : i ≠ j) : Contact G (F i) (F j) := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals first | exact he₁ | exact he₂ | exact he₃ | exact he₄ | exact he₅ | exact he₆ |
      exact he₁.rev | exact he₂.rev | exact he₃.rev | exact he₄.rev | exact he₅.rev | exact he₆.rev
  refine ⟨fun i => ↑(F i),?_,fun i j hij => Finset.disjoint_coe.mpr (hdis i j hij),?_,
    fun i j hij => hedge i j hij⟩
  · intro i
    fin_cases i
    · exact ⟨x,hx⟩
    · exact ⟨a,ha'⟩
    · exact ⟨b,hb'⟩
    · exact ⟨c,hc'⟩
  · intro i
    fin_cases i
    · exact hd.connected hx
    · exact ha.connected ha'
    · exact hb.connected hb'
    · exact hc.connected hc'

private lemma SplitAt.four (ht : SplitAt G T a b i j) (hc : Linked G C)
    (hs : Disjoint C T) (hx : Disjoint L T) (hx' : Disjoint L C)
    (he : ∃ u ∈ C, G.Adj u i) (he' : ∃ v ∈ C, G.Adj v j)
    (hc' : c ∈ C) (hl : Linked G L) (hxa : Door G L a) (hxb : Door G L b) (hxc : Door G L c) :
    HasK4Minor G := by
  obtain ⟨A,B,ha,hb,hd,h₁,h₂,h₃,h₄,hi,hj,he₀⟩ := ht
  obtain ⟨u,hu,hui⟩ := he
  obtain ⟨v,hv,hvj⟩ := he'
  exact four_parts h₁ h₂ hc hd (hs.symm.mono_left ha) (hs.symm.mono_left hb)
    (hx.mono_right ha) (hx.mono_right hb) hx' he₀
    ⟨i,hi,u,hu,hui.symm⟩ ⟨j,hj,v,hv,hvj.symm⟩ h₃ h₄ hc' hl hxa hxb hxc

/-- In a graph excluding a K4 minor, three neighbors of a disjoint connected set
have a common separating vertex in any connected part containing the three. -/
private theorem gate_median (hn : ¬ HasK4Minor G) (hl : Linked G S) (hL : Linked G L) (hx : Disjoint L S)
    (ha : a ∈ S) (_hb : b ∈ S) (hc : c ∈ S)
    (hxa : Door G L a) (hxb : Door G L b) (hxc : Door G L c) :
    ∃ z ∈ S, Between G S z a b ∧ Between G S z a c ∧ Between G S z b c := by
  by_cases hh : Between G S c a b
  · exact ⟨c,hc,hh,fun _ _ _ _ h => h,fun _ _ _ _ h => h⟩
  unfold Between at hh
  push Not at hh
  obtain ⟨T,hT,hT',hat,hbt,hct⟩ := hh
  let L := S.powerset.filter fun C =>
    Linked G C ∧ c ∈ C ∧ ∃ U ⊆ S, Disjoint C U ∧ Linked G U ∧ a ∈ U ∧ b ∈ U
  have h₁ : Linked G {c} := by
    intro P i hi hp _ j hj
    rwa [mem_singleton.mp hj,← mem_singleton.mp hi]
  have h₂ : L.Nonempty := ⟨{c},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hc),
    h₁,mem_singleton_self _,T,hT,disjoint_singleton_left.mpr hct,hT',hat,hbt⟩⟩
  obtain ⟨C,hC,hmax⟩ := exists_max_image L Finset.card h₂
  obtain ⟨hC,hconn,hc',U,hU,hdis',hU',hau,hbu⟩ := mem_filter.mp hC
  have hs := mem_powerset.mp hC
  obtain ⟨A,hA,hm⟩ := linked_minimal hU' hau hbu
  have hA' := hA.trans hU
  have hdis := hdis'.mono_right hA
  have hac := disjoint_right.mp hdis' hau
  have hbc := disjoint_right.mp hdis' hbu
  have maximal (i) (hi : i ∈ C) (j) (hj : j ∈ S) (hne : j ∉ C) (had : G.Adj i j) :
      ∀ B ⊆ S, Disjoint C B → Linked G B → a ∈ B → b ∈ B → j ∈ B := by
    intro B hB hd hl' ha' hb'
    by_contra hj'
    have hjc : insert j C ∈ L :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj hs),hconn.insert_vertex hi had,
        mem_insert_of_mem hc',B,hB,disjoint_insert_left.mpr ⟨hj',hd⟩,hl',ha',hb'⟩
    have hlt := hmax _ hjc
    rw [card_insert_of_notMem hne] at hlt
    omega
  obtain ⟨i,hi,z,hz,hz',hiz⟩ := hl.out hs hc' ha hac
  have h₃ : ∀ j ∈ C, ∀ v ∈ S, v ∉ C → G.Adj j v → v = z := by
    intro j hj v hv hv' hjv
    by_contra hvz
    have hza := maximal _ hi _ hz hz' hiz A hA' hdis hm.1 hm.2.1 hm.2.2.1
    have hva := maximal _ hj _ hv hv' hjv A hA' hdis hm.1 hm.2.1 hm.2.2.1
    apply hn
    rcases hm.split hva hza hvz with ht|ht
    · exact ht.four hconn hdis (hx.mono_right hA') (hx.mono_right hs)
        ⟨j,hj,hjv⟩ ⟨i,hi,hiz⟩ hc' hL hxa hxb hxc
    exact ht.four hconn hdis (hx.mono_right hA') (hx.mono_right hs)
      ⟨i,hi,hiz⟩ ⟨j,hj,hjv⟩ hc' hL hxa hxb hxc
  refine ⟨z,hz,?_,Between.barrier h₃ hc' hac,Between.barrier h₃ hc' hbc⟩
  intro B hB hl' ha' hb'
  by_contra ht
  apply ht
  refine maximal _ hi _ hz hz' hiz B hB ?_ hl' ha' hb'
  exact disjoint_left.mpr fun j hj hj' => ht (Between.barrier h₃ hj hac B hB hl' ha' hj')

private lemma Round.linked (h : Round G C) : Linked G C :=
  fun P _ hi hp hs => h.go hi P hp hs

private lemma Round.avoid (h : Round G C) (hz : x ∈ C) (ht : Between G C x a b)
    (ha : a ∈ C) (hb : b ∈ C) : x = a ∨ x = b := by
  by_contra! hn
  have h₁ : a ∈ C \ {x} := mem_sdiff.mpr ⟨ha,mt mem_singleton.mp (Ne.symm hn.1)⟩
  have h₂ : b ∈ C \ {x} := mem_sdiff.mpr ⟨hb,mt mem_singleton.mp (Ne.symm hn.2)⟩
  have hs : ({x} : Finset V) ⊂ C :=
    ⟨singleton_subset_iff.mpr hz,fun hh => (mem_sdiff.mp h₁).2 (hh ha)⟩
  obtain ⟨_,hp⟩ := h.other hs (.one x) h₁
  have hl : Linked G (C \ {x}) := fun _ _ hi ht hq => hp.propagate hq hi ht
  exact (mem_sdiff.mp (ht _ sdiff_subset hl h₁ h₂)).2 (mem_singleton_self _)

private lemma Round.gates (h : Round G C) (hn : ¬ HasK4Minor G) (hl : Linked G L)
    (hs : Disjoint L C) (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    (he : Door G L a) (he' : Door G L b) (hc : c ∈ C) (hg : Door G L c) :
    c = a ∨ c = b := by
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := gate_median hn h.linked hl hs ha hb hc he he' hg
  rcases h.avoid hz h₁ ha hb with rfl|rfl
  · exact .inl ((h.avoid hz h₃ hb hc).resolve_left hab).symm
  exact .inr ((h.avoid hz h₂ ha hc).resolve_left hab.symm).symm

end

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

/-! ## The pieces outside the new core -/

section

variable {p : V → V} {r : V → T}

private def MaxThick (G : SimpleGraph V) (U D : Finset V) : Prop :=
  Thick G D ∧ D ⊆ U ∧ ∀ A ⊆ U, Thick G A → A ⊆ D

omit [Fintype V] in
private lemma Crown.max_thick (k : Crown G U D p r) : MaxThick G U D :=
  ⟨k.thick,k.sub,fun _ hs ht => k.maximal ht hs⟩

omit [Fintype V] in
private lemma MaxThick.fixed (k : MaxThick G U D) : Fixed G U D := by
  refine ⟨k.2.1,?_⟩
  intro f hf he
  have hle := k.2.2 _ hf (he.image.thick (Finset.Subset.refl _) k.1)
  exact eq_of_subset_of_card_le hle (card_image_of_injective _ f.injective).ge

omit [Fintype V] in
private lemma MaxThick.remove (k : MaxThick G U D) (ha : A ⊆ U \ D) (hne : A.Nonempty) :
    ∃ i ∈ A, (nbr G (D ∪ A) i).card ≤ 1 := by
  by_contra! hn
  have ht : Thick G (D ∪ A) := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (k.1 _ hi).trans (card_le_card (nbr_le _ _ subset_union_left))
    exact hn _ hi
  obtain ⟨i,hi⟩ := hne
  exact (mem_sdiff.mp (ha hi)).2
    (k.2.2 _ (union_subset k.2.1 (ha.trans sdiff_subset)) ht (mem_union_right _ hi))

private lemma Aligned.out_mark (h : Aligned G H σ U u x) (k : MaxThick G U D)
    (ha : Piece G A (U \ D)) (hne : A.Nonempty) : ∃ i ∈ A, G.Adj x i := by
  obtain ⟨i,hi,hsmall⟩ := k.remove ha.1 hne
  refine ⟨i,hi,?_⟩
  by_contra hx
  have hu := (mem_sdiff.mp (ha.1 hi)).1
  have hs : nbr G univ i ⊆ nbr G (D ∪ A) i := by
    intro j hj
    have he := (mem_filter.mp hj).2
    have hj' : j ∈ U := (h.part _).mpr
      ⟨fun e => h.no_leaf_edge hu (e ▸ he),fun e => hx (e ▸ he.symm)⟩
    refine mem_filter.mpr ⟨?_,he⟩
    by_cases hh : j ∈ D
    · exact mem_union_left _ hh
    exact mem_union_right _ (ha.2 _ hi _ (mem_sdiff.mpr ⟨hj',hh⟩) he)
  have h₁ := card_le_card hs
  rw [nbr_all] at h₁
  have := h.thick _ ((h.part _).mp hu).1
  omega

private lemma Aligned.ext_linked (h : Aligned G H σ U u x) (k : MaxThick G U D) :
    Linked G (insert x (U \ D)) := by
  have go (P : V → Prop) (hp : P x)
      (hs : ∀ i ∈ insert x (U \ D), ∀ j ∈ insert x (U \ D), G.Adj i j → P i → P j)
      (j) (hj : j ∈ insert x (U \ D)) : P j := by
    rcases mem_insert.mp hj with e|hj
    · exact e.symm ▸ hp
    obtain ⟨A,ha,hA,ht⟩ := component_at G hj
    obtain ⟨i,hi,he⟩ := h.out_mark k ht ⟨_,ha⟩
    exact hA P i hi (hs _ (mem_insert_self _ _) _ (mem_insert_of_mem (ht.1 hi)) he hp)
      (fun _ hi _ hj => hs _ (mem_insert_of_mem (ht.1 hi)) _ (mem_insert_of_mem (ht.1 hj))) j ha
  intro P i hi hp hs j hj
  refine go P ?_ hs j hj
  by_contra hn
  exact go (fun k => ¬ P k) hn (fun _ hu _ hv ha => mt (hs _ hv _ hu ha.symm)) i hi hp

private lemma Aligned.entrances (h : Aligned G H σ U u x) (k : MaxThick G U D)
    (hr : Round G D) (hn : ¬ HasK4Minor G)
    (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (he : Door G (insert x (U \ D)) i) (he' : Door G (insert x (U \ D)) j) :
    ∀ l ∈ D, Door G (insert x (U \ D)) l → l = i ∨ l = j := by
  have hd : Disjoint (insert x (U \ D)) D := disjoint_insert_left.mpr
    ⟨fun hx => ((h.part _).mp (k.2.1 hx)).2 rfl,Finset.disjoint_sdiff.symm⟩
  exact fun _ hl => hr.gates hn (h.ext_linked k) hd hi hj hne he he' hl

end

/-! ## Counting two pieces covering the graph -/

section

variable {p : V → V} {r : V → T}

private lemma MatchDeck.refit (h : MatchDeck G H σ)
    (hf : Moves G D H D f) (hg : ∀ i, i ∈ D ↔ g i ∈ D)
    (ho : ∀ i ∉ D, ∀ j ∉ D, G.Adj i j → H.Adj (g i) (g j))
    (hc : ∀ i ∈ D, ∀ j ∉ D, G.Adj i j → H.Adj (f i) (g j)) : Nonempty (G ≃g H) :=
  h.paste hf.adj ho (fun _ hi _ hj he => hj ((hg _).mpr (he ▸ (hf.mem _).mp hi))) hc

private lemma Aligned.on_base (h : Aligned G H σ U u x)
    (hs : D ⊆ U) (hf : Moves G D G D f) : Moves G D H D f :=
  ⟨hf.mem,fun _ hi _ hj => (hf.adj _ hi _ hj).trans
    (h.shape (hs ((hf.mem _).mp hi)) (hs ((hf.mem _).mp hj)))⟩

private lemma Aligned.sound_ext (h : Aligned G H σ U u x) (k : MaxThick G U D)
    (hp : Piece G A (U \ D)) (hne : A.Nonempty) : Sound G (pane D A u x) u := by
  have hu : u ∈ pane D A u x := pane_mem.mpr (.inl rfl)
  have hx : x ∈ pane D A u x := pane_mem.mpr (.inr (.inl rfl))
  refine ⟨hu,?_⟩
  intro i hi hne'
  rcases (pane_mem.mp hi).resolve_left hne' with rfl|hi|hi
  · obtain ⟨j,hj,hxj⟩ := h.out_mark k hp hne
    exact at_least_two hu (pane_mem.mpr (.inr (.inr (.inr hj))))
      (Ne.symm ((h.part _).mp (mem_sdiff.mp (hp.1 hj)).1).1) h.leaf.edge.symm hxj
  · exact (k.1 _ hi).trans (card_le_card (nbr_le _ _ (pane_sub _ _ _)))
  have hs : nbr G univ i ⊆ nbr G (pane D A u x) i := by
    intro j hj
    have he := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨pane_mem.mpr ?_,he⟩
    by_cases hu : j = u
    · exact .inl hu
    by_cases hx : j = x
    · exact .inr (.inl hx)
    refine .inr (.inr ?_)
    by_cases hd : j ∈ D
    · exact .inl hd
    exact .inr (hp.2 _ hi _ (mem_sdiff.mpr ⟨(h.part _).mpr ⟨hu,hx⟩,hd⟩) he)
  exact (h.thick _ hne').trans ((nbr_all _ _).ge.trans (card_le_card hs))

private lemma Aligned.pane_overlap (h : Aligned G H σ U u x)
    (hi : i ∈ U \ D) : i ∈ pane D A u x ↔ i ∈ A := by
  obtain ⟨hi,hd⟩ := mem_sdiff.mp hi
  obtain ⟨hu,hx⟩ := (h.part _).mp hi
  simp [pane_mem,hu,hx,hd]

private lemma Aligned.overlay (h : Aligned G H σ U u x) (k : MaxThick G U D)
    (ha : Piece G A (U \ D)) (hb : Piece G B (U \ D))
    (ha' : A.Nonempty) (hb' : B.Nonempty) (hab : A ∪ B = U \ D) (hd : Disjoint A B) :
    ∃ t f g : V ≃ V, t u = u ∧ t x = x ∧ (∀ i, i ∈ D ↔ t i ∈ D) ∧
      (∀ i ∈ A, t i = f i) ∧ (∀ i ∈ B, t i = g i) ∧
      (f x = x ∧ f u = σ u ∧ CopyPart G (pane D A u x) H f) ∧
      (g x = x ∧ g u = σ u ∧ CopyPart G (pane D B u x) H g) := by
  let L := pane D A u x
  let R := pane D B u x
  have hp : Sound G L u := h.sound_ext k ha ha'
  have hq : Sound G R u := h.sound_ext k hb hb'
  have hx : x ∈ L := pane_mem.mpr (.inr (.inl rfl))
  have hx' : x ∈ R := pane_mem.mpr (.inr (.inl rfl))
  have hl : L ≠ univ := by
    obtain ⟨i,hi⟩ := hb'
    intro he
    exact disjoint_right.mp hd hi (h.pane_overlap (A := A) (hb.1 hi) |>.mp
      (show i ∈ L by rw [he]; simp))
  have hr : R ≠ univ := by
    obtain ⟨i,hi⟩ := ha'
    intro he
    exact disjoint_left.mp hd hi ((h.pane_overlap (A := B) (ha.1 hi)).mp
      (show i ∈ R by rw [he]; simp))
  have hu : L ∪ R = univ := by
    apply eq_univ_of_forall
    intro i
    have ht : i ∈ A ∨ i ∈ B ↔ (i ≠ u ∧ i ≠ x) ∧ i ∉ D := by
      rw [← mem_union,hab,mem_sdiff,h.part]
    simp only [L,R,mem_union,pane_mem]
    tauto
  obtain ⟨e,f,hc,⟨⟨hf,hfu⟩,hg,hgu⟩⟩ := h.deck.span h.leaf.deg hp hq hl hr hu
  let g := e.trans f
  have hfx := h.parent hp.1 hx hf hfu
  have hgx := h.parent hq.1 hx' hg hgu
  have hfd := mem_stable (h.fixed k.fixed (pane_sub _ _ _) hf hfu hfx)
  have hgd := mem_stable (h.fixed k.fixed (pane_sub _ _ _) hg hgu hgx)
  have hn := over_complement hc (by
    intro i hi hi'
    rcases pane_mem.mp hi with hi|hi|hi|hi
    · subst i
      rw [show e u = u from f.injective (hgu.trans hfu.symm)]
      exact hp.1
    · subst i
      rw [show e x = x from f.injective (hgx.trans hfx.symm)]
      exact hx
    · exact pane_sub _ _ _ ((hfd (e i)).mpr ((hgd i).mp hi))
    exact (disjoint_left.mp hd hi ((h.pane_overlap (ha.1 hi)).mp hi')).elim)
  have hinj := paste_injective (A := L) (f := f) (g := g)
    (fun i hi j hj he => hn j hj ((f.injective he) ▸ hi))
  let t := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have ht (i) (hi : i ∈ L) : t i = f i := if_pos hi
  have ht' (i) (hi : i ∉ L) : t i = g i := if_neg hi
  refine ⟨t,f,g,(ht _ hp.1).trans (hfu.trans h.at_u),(ht _ hx).trans hfx,?_,
    fun i hi => ht _ ((h.pane_overlap (ha.1 hi)).mpr hi),?_,⟨hfx,hfu,hf⟩,hgx,hgu,hg⟩
  · intro i
    by_cases hi : i ∈ L
    · rw [ht _ hi,hfd]
    rw [ht' _ hi,hgd]
  exact fun _ hi => ht' _ (mt (h.pane_overlap (hb.1 hi)).mp (disjoint_right.mp hd hi))

end

/-! ## Matching the points of attachment -/

section

variable {p : V → V} {r : V → T} {a b : V} {t : V ≃ V}

private def sector (U D : Finset V) (p : V → V) (a : V) := (U \ D).filter (fun i => p i = a)

omit [Fintype V] in
private lemma sector_mem : i ∈ sector U D p a ↔ i ∈ U \ D ∧ p i = a := mem_filter

omit [Fintype V] in
private lemma Crown.sector_piece (k : Crown G U D p r) (a : V) : Piece G (sector U D p a) (U \ D) := by
  refine ⟨filter_subset _ _,?_⟩
  intro i hi j hj he
  obtain ⟨hi,hi'⟩ := sector_mem.mp hi
  obtain ⟨hi,hid⟩ := mem_sdiff.mp hi
  exact sector_mem.mpr ⟨hj,(k.locality hi hid (mem_sdiff.mp hj).1 he).trans hi'⟩

omit [Fintype V] in
private lemma Crown.border_site (k : Crown G U D p r) (hi : i ∈ D) (hj : j ∈ U \ D)
    (he : G.Adj i j) : p j = i := by
  obtain ⟨hj,hd⟩ := mem_sdiff.mp hj
  exact (k.locality hj hd (k.sub hi) he.symm).symm.trans (k.fix _ hi)

omit [Fintype V] in
private lemma Crown.sector_edge (k : Crown G U D p r) (hl : Linked G U) (hi : i ∈ U \ D) :
    ∃ j ∈ U \ D, G.Adj (p i) j := by
  have hS := k.sector_piece (p i)
  have hpi := k.proj _ (mem_sdiff.mp hi).1
  obtain ⟨j,hj,v,hv,hv',h₁⟩ :=
    hl.out (hS.1.trans sdiff_subset) (sector_mem.mpr ⟨hi,rfl⟩) (k.sub hpi)
      (fun he => (mem_sdiff.mp (hS.1 he)).2 hpi)
  have hvd : v ∈ D := by
    by_contra hh
    exact hv' (hS.2 _ hj _ (mem_sdiff.mpr ⟨hv,hh⟩) h₁)
  have he := (k.border_site hvd (hS.1 hj) h₁.symm).symm.trans (sector_mem.mp hj).2
  exact ⟨_,hS.1 hj,he ▸ h₁.symm⟩

private lemma Aligned.reverse_sector (h : Aligned G H σ U u x) (k : Crown G U D p r)
    (hfx : f x = x) (hfu : f u = σ u)
    (hf : CopyPart G (pane D (sector U D p a) u x) H f)
    (hi : i ∈ D) (hj : j ∈ sector U D p a) (ha : G.Adj i (f j)) : i = f a := by
  have hfd := mem_stable (h.fixed k.max_thick.fixed (pane_sub _ _ _) hf hfu hfx)
  have hi' : f.symm i ∈ D := (hfd _).mpr (by simpa)
  have hj' := (sector_mem.mp hj).1
  have hj₁ := (h.holds hfu hfx _).mp (mem_sdiff.mp hj').1
  have hi₁ := (h.shape (k.sub hi) hj₁).mp ha
  have had := (hf _ (pane_sub _ _ _ hi') _ ((h.pane_overlap hj').mpr hj)).mpr
    (by rw [f.apply_symm_apply]; exact hi₁)
  have he := (k.border_site hi' hj' had).symm.trans (sector_mem.mp hj).2
  rw [← he,f.apply_symm_apply]

private lemma Aligned.cross_sector (h : Aligned G H σ U u x) (k : Crown G U D p r)
    (hf : CopyPart G (pane D (sector U D p a) u x) H f) (hfa : t a = f a)
    (hi : i ∈ D) (hj : j ∈ sector U D p a) (ha : G.Adj i j) : H.Adj (t i) (f j) := by
  obtain ⟨hj',he⟩ := sector_mem.mp hj
  have e := (k.border_site hi hj' ha).symm.trans he
  have he' : t i = f i := by rw [e,hfa]
  rw [he']
  exact (hf _ (pane_sub _ _ _ hi) _ ((h.pane_overlap hj').mpr hj)).mp ha

private lemma Aligned.two_sites (h : Aligned G H σ U u x) (k : Crown G U D p r) (hr : Round G D)
    (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b)
    (ha' : ∃ v ∈ U \ D, G.Adj a v) (hb' : ∃ v ∈ U \ D, G.Adj b v)
    (hc : sector U D p a ∪ sector U D p b = U \ D)
    (hf : f x = x ∧ f u = σ u ∧ CopyPart G (pane D (sector U D p a) u x) H f)
    (hg : g x = x ∧ g u = σ u ∧ CopyPart G (pane D (sector U D p b) u x) H g)
    (htu : t u = u) (htx : t x = x) (ht : ∀ i, i ∈ D ↔ t i ∈ D)
    (htf : ∀ i ∈ sector U D p a, t i = f i) (htg : ∀ i ∈ sector U D p b, t i = g i) :
    ∃ e, Moves G D H D e ∧ e a = f a ∧ e b = g b := by
  have he (i) (hi : i ∈ D) (h₁ : ∃ v ∈ U \ D, G.Adj i v) : i = f a ∨ i = g b := by
    obtain ⟨v,hv,hiv⟩ := h₁
    obtain ⟨j,rfl⟩ := t.surjective v
    have hj : j ∈ U \ D := mem_sdiff.mpr
      ⟨(h.holds (htu.trans h.at_u.symm) htx _).mpr (mem_sdiff.mp hv).1,
        mt (ht _).mp (mem_sdiff.mp hv).2⟩
    rw [← hc,mem_union] at hj
    rcases hj with hj|hj
    · rw [htf _ hj] at hiv
      exact .inl (h.reverse_sector k hf.1 hf.2.1 hf.2.2 hi hj hiv)
    rw [htg _ hj] at hiv
    exact .inr (h.reverse_sector k hg.1 hg.2.1 hg.2.2 hi hj hiv)
  rcases he _ ha ha' with h₁|h₁
  · have h₂ := (he _ hb hb').resolve_left (fun h' => hne (h₁.trans h'.symm))
    exact ⟨_,h.on_base k.sub (reflexive _ _),h₁,h₂⟩
  have h₂ := (he _ hb hb').resolve_right (fun h' => hne (h₁.trans h'.symm))
  obtain ⟨e,he,h₃,h₄⟩ := hr.swap ha hb
  exact ⟨e,h.on_base k.sub he,h₃.trans h₂,h₄.trans h₁⟩

end

/-! ## Reconstruction with two points of attachment -/

section

variable {p : V → V} {r : V → T} {a b : V} {t : V ≃ V}

private lemma Aligned.outside_cover (h : Aligned G H σ U u x) (hp : Piece G A (U \ D))
    (hf : f x = x ∧ f u = σ u ∧ CopyPart G (pane D A u x) H f)
    (htu : t u = u) (htx : t x = x) (ht : ∀ i ∈ A, t i = f i)
    (hi : i ∈ A) (hj : j ∉ D) (he : G.Adj i j) : H.Adj (t i) (t j) := by
  rw [ht _ hi]
  have hi' := (h.pane_overlap (hp.1 hi)).mpr hi
  by_cases hju : j = u
  · rw [hju,htu,← h.at_u,← hf.2.1]
    exact (hf.2.2 _ hi' _ (pane_mem.mpr (.inl rfl))).mp (hju ▸ he)
  by_cases hjx : j = x
  · rw [hjx,htx,← hf.1]
    exact (hf.2.2 _ hi' _ (pane_mem.mpr (.inr (.inl rfl)))).mp (hjx ▸ he)
  have hj' := hp.2 _ hi _ (mem_sdiff.mpr ⟨(h.part _).mpr ⟨hju,hjx⟩,hj⟩) he
  rw [ht _ hj']
  exact (hf.2.2 _ hi' _ ((h.pane_overlap (hp.1 hj')).mpr hj')).mp he

private lemma Aligned.join_sides (h : Aligned G H σ U u x) (k : Crown G U D p r)
    (hl : Linked G U) (hr : Round G D) (hn : ¬ HasK4Minor G)
    (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b)
    (ha' : ∃ v ∈ U \ D, G.Adj a v) (hb' : ∃ v ∈ U \ D, G.Adj b v) :
    Nonempty (G ≃g H) := by
  have ain := ha'
  have bin := hb'
  obtain ⟨v,hv,hav⟩ := ain
  obtain ⟨w,hw,hbw⟩ := bin
  have hs := h.entrances k.max_thick hr hn ha hb hne
    ⟨v,mem_insert_of_mem hv,hav.symm⟩ ⟨w,mem_insert_of_mem hw,hbw.symm⟩
  let A := sector U D p a
  let B := sector U D p b
  have hA := k.sector_piece a
  have hB := k.sector_piece b
  have hv' : v ∈ A := sector_mem.mpr ⟨hv,k.border_site ha hv hav⟩
  have hw' : w ∈ B := sector_mem.mpr ⟨hw,k.border_site hb hw hbw⟩
  have hc : A ∪ B = U \ D := by
    refine Finset.Subset.antisymm (union_subset hA.1 hB.1) ?_
    intro i hi
    obtain ⟨j,hj,he⟩ := k.sector_edge hl hi
    rcases hs _ (k.proj _ (mem_sdiff.mp hi).1) ⟨_,mem_insert_of_mem hj,he.symm⟩ with he|he
    · exact mem_union_left _ (sector_mem.mpr ⟨hi,he⟩)
    exact mem_union_right _ (sector_mem.mpr ⟨hi,he⟩)
  have hd : Disjoint A B := disjoint_left.mpr fun _ hi hj =>
    hne ((sector_mem.mp hi).2.symm.trans (sector_mem.mp hj).2)
  obtain ⟨t,f,g,htu,htx,ht,htf,htg,hf,hg⟩ := h.overlay k.max_thick hA hB ⟨_,hv'⟩ ⟨_,hw'⟩ hc hd
  obtain ⟨e,he,hea,heb⟩ := h.two_sites k hr ha hb hne ha' hb' hc hf hg htu htx ht htf htg
  have outside (i) (hi : i ∈ U \ D) (j) (hj : j ∉ D) (ha : G.Adj i j) :
      H.Adj (t i) (t j) := by
    rw [← hc,mem_union] at hi
    exact hi.elim (fun hi => h.outside_cover hA hf htu htx htf hi hj ha)
      (fun hi => h.outside_cover hB hg htu htx htg hi hj ha)
  apply h.deck.refit he ht
  · intro i hi j hj hij
    by_cases hi' : i ∈ U
    · exact outside _ (mem_sdiff.mpr ⟨hi',hi⟩) _ hj hij
    by_cases hj' : j ∈ U
    · exact (outside _ (mem_sdiff.mpr ⟨hj',hj⟩) _ hi hij.symm).symm
    rw [h.part] at hi' hj'
    by_cases h₁ : i = u
    · rw [h₁] at hij ⊢
      rw [(h.leaf _).mp hij,htu,htx]
      exact h.leaf'.edge
    have h₂ : j = u := by
      by_contra h₂
      exact hij.ne ((not_not.mp (fun hn => hi' ⟨h₁,hn⟩)).trans
        (not_not.mp (fun hn => hj' ⟨h₂,hn⟩)).symm)
    rw [h₂] at hij ⊢
    rw [(h.leaf _).mp hij.symm,htu,htx]
    exact h.leaf'.edge.symm
  intro i hi j hj hij
  have hju : j ≠ u := fun e => h.no_leaf_edge (k.sub hi) (e ▸ hij)
  by_cases hjx : j = x
  · rw [hjx] at hij ⊢
    rw [htx]
    rcases hs _ hi ⟨x,mem_insert_self _ _,hij.symm⟩ with ea|eb
    · rw [ea] at hij ⊢
      rw [hea,← hf.1]
      exact (hf.2.2 _ (pane_sub _ _ _ ha) _ (pane_mem.mpr (.inr (.inl rfl)))).mp hij
    rw [eb] at hij ⊢
    rw [heb,← hg.1]
    exact (hg.2.2 _ (pane_sub _ _ _ hb) _ (pane_mem.mpr (.inr (.inl rfl)))).mp hij
  have hj' := mem_sdiff.mpr ⟨(h.part _).mpr ⟨hju,hjx⟩,hj⟩
  rw [← hc,mem_union] at hj'
  rcases hj' with hj'|hj'
  · rw [htf _ hj']
    exact h.cross_sector k hf.2.2 hea hi hj' hij
  rw [htg _ hj']
  exact h.cross_sector k hg.2.2 heb hi hj' hij

end

/-! ## Comparing sections of a cycle -/

section

variable {a b : V}

omit [Fintype V] in
private lemma restrict_perm (t : V → V) (hinj : ∀ i ∈ A, ∀ j ∈ A, t i = t j → i = j) :
    ∃ f : V ≃ V, ∀ i ∈ A, f i = t i := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨f,hf⟩ := ih (fun _ hi _ hj => hinj _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj))
    refine ⟨f.trans (Equiv.swap (f x) (t x)),?_⟩
    intro i hi
    rw [Equiv.trans_apply]
    rcases mem_insert.mp hi with rfl|hi
    · rw [Equiv.swap_apply_left]
    have hi' : i ≠ x := fun e => hx (e ▸ hi)
    have hn : f i ≠ t x := by
      rw [hf i hi]
      exact mt (hinj _ (mem_insert_of_mem hi) _ (mem_insert_self _ _)) hi'
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hi') hn,hf i hi]

omit [Fintype V] in
private lemma Fits.perm {d : T} (hp : Fits G A x d) (hq : Fits H B y d) :
    ∃ f : V ≃ V, Moves G A H B f ∧ f x = y := by
  obtain ⟨t,ht,he⟩ := hp.maps hq
  obtain ⟨f,hf⟩ := restrict_perm t ht.inj
  have h : A.image f = B := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [hf _ hj]
      exact ht.mem j hj
    rw [card_image_of_injective _ f.injective,hp.card,hq.card]
  refine ⟨f,⟨?_,?_⟩,(hf _ hp.mem).trans he⟩
  · intro i
    rw [← h]
    simp
  intro i hi j hj
  rw [hf _ hi,hf _ hj]
  exact (ht.adj i hi j hj).symm

omit [Fintype V] in
private lemma Round.segment (h : Round G C) (ha : A ⊂ C) (hl : Linked G A)
    (hi : i ∈ A) (hb : (nbr G A i).card ≤ 1) : Fits G A i (LeafRec.rod A.card) := by
  obtain ⟨S,d,hp,hs⟩ := h.piece ha hi
  have heq := Finset.Subset.antisymm hp.1 (hl.within hp (Finset.Subset.refl _) hi hs.mem)
  subst S
  have ht : Thin G A i := fun _ hj _ =>
    (card_le_card (nbr_le _ _ ha.1)).trans (h.two _ (ha.1 hj)).le
  rw [hs.card,hs.rod_eq ht hb]
  exact hs

private lemma Round.equal_sections (h : Round G C)
    (ha : A ⊂ C) (hb : B ⊂ C) (hla : Linked G A) (hlb : Linked G B)
    (hx : x ∈ A) (hy : y ∈ B) (h₁ : (nbr G A x).card ≤ 1) (h₂ : (nbr G B y).card ≤ 1)
    (he : A.card = B.card) :
    ∃ f : V ≃ V, Moves G C G C f ∧ Moves G A G B f ∧ f x = y := by
  have p := h.segment ha hla hx h₁
  have q := h.segment hb hlb hy h₂
  obtain ⟨f,hf,hxy⟩ := p.perm (he.symm ▸ q : Fits G B y (LeafRec.rod A.card))
  have hc := h.split_degree ha.1 (ha.1 hx)
  have hd := h.split_degree hb.1 (hb.1 hy)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (nbr G (C \ A) x).card by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nbr G (C \ B) y).card by omega)
  obtain ⟨hu,hxu⟩ := mem_filter.mp hu
  obtain ⟨hw,hyw⟩ := mem_filter.mp hw
  obtain ⟨e,het,he',_,he''⟩ := h.extend h (reflexive _ _) ha.1 hb.1 p hf hu hxu hw
    (by rwa [hxy])
  refine ⟨e,het,⟨?_,fun _ hi _ hj => het.adj _ (ha.1 hi) _ (ha.1 hj)⟩,(he' _ hx).trans hxy⟩
  intro i
  constructor
  · intro hi
    rw [he' _ hi]
    exact (hf.mem _).mp hi
  intro hi
  by_contra hh
  exact (mem_sdiff.mp ((he''.mem _).mp (mem_sdiff.mpr
    ⟨(het.mem _).mpr (hb.1 hi),hh⟩))).2 hi

omit [Fintype V] in
private lemma Piece.internal (h : Piece G B A) (hi : i ∈ B) : nbr G A i = nbr G B i := by
  apply Finset.Subset.antisymm _ (nbr_le _ _ h.1)
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h.2 _ hi _ hj he,he⟩

omit [Fintype V] in
private lemma two_ends {d : T} (hp : Fits G B i d) (hi : 1 ≤ (nbr G B i).card) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ (nbr G B a).card ≤ 1 ∧ (nbr G B b).card ≤ 1 := by
  have hrest (j) (hj : j ∈ B) (hd : 1 ≤ (nbr G B j).card) :
      ∃ k ∈ B, k ≠ j ∧ (nbr G B k).card ≤ 1 := by
    by_contra! h
    have hl := Finset.sum_le_sum (s := B.erase j) (f := fun _ => 2)
      (g := fun k => (nbr G B k).card) (fun k hk => h k (mem_erase.mp hk).2 (mem_erase.mp hk).1)
    rw [sum_const,smul_eq_mul] at hl
    have h₁ := sum_erase_add B (fun k => (nbr G B k).card) hj
    have h₂ := card_erase_add_one hj
    have h₃ := hp.sum_degree
    omega
  obtain ⟨a,ha,hne,ha'⟩ := hrest i hp.mem hi
  have hl : Linked G B := fun _ _ hi ht hq => hp.propagate hq hi ht
  obtain ⟨v,hv,w,hw,_,he⟩ :=
    hl.out (singleton_subset_iff.mpr ha) (mem_singleton_self _) hp.mem (mt mem_singleton.mp hne.symm)
  rw [mem_singleton.mp hv] at he
  obtain ⟨b,hb,hba,hb'⟩ := hrest a ha (card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,he⟩⟩)
  exact ⟨a,ha,b,hb,hba.symm,ha',hb'⟩

omit [Fintype V] in
private lemma Round.capped (h : Round G C) (ha : A ⊂ C) (hbig : 2 ≤ A.card)
    (h₁ : ∀ i ∈ A, i ≠ z → 1 ≤ (nbr G A i).card)
    (h₂ : ∀ i ∈ A, (nbr G A i).card ≤ 1 → i = z ∨ i = b) :
    Linked G A ∧ z ∈ A ∧ b ∈ A ∧
      ∀ i ∈ A, (nbr G A i).card ≤ 1 ↔ i = z ∨ i = b := by
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ A, i ≠ z := by
    by_contra! hh
    have := card_le_card (show A ⊆ {z} from fun _ hi => mem_singleton.mpr (hh _ hi))
    rw [card_singleton] at this
    omega
  obtain ⟨B,d,hp,hq⟩ := h.piece ha hi
  have h₃ := h₁ i hi hi'
  rw [hp.internal hq.mem] at h₃
  obtain ⟨u,hu,v,hv,huv,hu',hv'⟩ := two_ends hq h₃
  rw [← hp.internal hu] at hu'
  rw [← hp.internal hv] at hv'
  have h₄ : (u = z ∧ v = b) ∨ (u = b ∧ v = z) := by
    have h₅ := h₂ _ (hp.1 hu) hu'
    have h₆ := h₂ _ (hp.1 hv) hv'
    grind
  have h₅ (x) (hx : x = z ∨ x = b) : x ∈ B ∧ (nbr G A x).card ≤ 1 := by
    have he : x = u ∨ x = v := by grind
    rcases he with rfl|rfl
    · exact ⟨hu,hu'⟩
    exact ⟨hv,hv'⟩
  have heq : A = B := by
    refine Finset.Subset.antisymm ?_ hp.1
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := not_subset.mp hn
    have ht : Thick G (A \ B) := by
      intro x hx
      have he : Piece G (A \ B) A := ⟨sdiff_subset,fun _ hi _ hj ha =>
        mem_sdiff.mpr ⟨hj,fun he => (mem_sdiff.mp hi).2 (hp.2 _ he _ (mem_sdiff.mp hi).1 ha.symm)⟩⟩
      rw [← he.internal hx]
      by_contra! hh
      exact (mem_sdiff.mp hx).2 (h₅ _ (h₂ _ (mem_sdiff.mp hx).1 (by omega))).1
    have hs : A \ B ⊂ C := ⟨sdiff_subset.trans ha.1,fun he => ha.2 (he.trans sdiff_subset)⟩
    have hl := h.less hs ⟨_,mem_sdiff.mpr ⟨hj,hj'⟩⟩
    have hu := Finset.sum_le_sum (s := A \ B) (f := fun _ => 2)
      (g := fun i => (nbr G (A \ B) i).card) ht
    rw [sum_const,smul_eq_mul] at hu
    omega
  have hl : Linked G B := fun _ _ hi ht hq' => hq.propagate hq' hi ht
  exact ⟨heq.symm ▸ hl,hp.1 (h₅ _ (.inl rfl)).1,hp.1 (h₅ _ (.inr rfl)).1,
    fun _ hi => ⟨h₂ _ hi,fun he => (h₅ _ he).2⟩⟩

end

/-! ## Regular remainders -/

section

private lemma Aligned.flip (h : Aligned G H σ U u x) : Aligned H G σ.symm U u x := by
  refine ⟨h.deck.symm,h.leaf',h.leaf,?_,h.agree.symm,σ.symm_apply_eq.mpr h.at_u.symm,
    σ.symm_apply_eq.mpr h.at_x.symm,h.part⟩
  intro i hi
  have hh := h.thick (σ.symm i) (by rw [Ne,Equiv.symm_apply_eq,h.at_u]; exact hi)
  rwa [h.deck.1,σ.apply_symm_apply] at hh

private lemma Aligned.in_place (h : Aligned G H σ U u x) (hs : D ⊆ U) :
    Moves G D H D (Equiv.refl V) := h.on_base hs (reflexive _ _)

private lemma Aligned.round_base (h : Aligned G H σ U u x) (hs : D ⊆ U) (hr : Round G D) :
    Round H D := by
  refine ⟨fun i hi => ((h.in_place hs).degree hi).symm.trans (hr.two _ hi),?_⟩
  exact fun A ha hn hh => hr.reach _ ha hn fun _ hi _ hj he =>
    hh _ hi _ hj ((h.shape (hs (ha hi)) (hs hj)).mp he)

private lemma Aligned.max_base (h : Aligned G H σ U u x) (k : MaxThick G U D) :
    MaxThick H U D :=
  ⟨fun _ hi => (k.1 _ hi).trans ((h.in_place k.2.1).degree hi).le,k.2.1,
    fun A ha ht => k.2.2 A ha fun i hi => (ht i hi).trans ((h.in_place ha).degree hi).ge⟩

private lemma Aligned.link_base (h : Aligned G H σ U u x) (hl : Linked G U) : Linked H U :=
  fun P _ hi hp hs => hl P _ hi hp fun _ hi _ hj he => hs _ hi _ hj ((h.shape hi hj).mp he)

omit [Fintype V] in
private lemma Moves.regular_erase (h : Moves G (C.erase x) G (C.erase y) f)
    {d : ℕ} (hx : x ∈ C) (hy : y ∈ C)
    (hr : ∀ i ∈ C.erase x, (nbr G (C.erase x) i).card = d) :
    Moves G C G C (Equiv.swap x y) := by
  have h₁ (i) (hi : i ∈ C.erase y) : (nbr G (C.erase y) i).card = d := by
    obtain ⟨v,rfl⟩ := f.surjective i
    have hv := (h.mem _).mpr hi
    rw [← h.degree hv,hr _ hv]
  have h₂ (i : V) (hi : i ∈ C) (hix : i ≠ x) (hiy : i ≠ y) :
      G.Adj i x ↔ G.Adj i y := by
    have h₃ := degree_erase G C x i hx
    have h₄ := degree_erase G C y i hy
    rw [hr _ (mem_erase.mpr ⟨hix,hi⟩)] at h₃
    rw [h₁ _ (mem_erase.mpr ⟨hiy,hi⟩)] at h₄
    split_ifs at h₃ h₄ <;> first | omega | tauto
  constructor
  · intro i
    by_cases he : i = x
    · simp [he,hx,hy]
    by_cases he' : i = y
    · simp [he',hx,hy]
    rw [Equiv.swap_apply_of_ne_of_ne he he']
  have h₅ (i) (hi : i ∈ C) :
      (G.Adj i x ↔ G.Adj (Equiv.swap x y i) y) ∧
      (G.Adj i y ↔ G.Adj (Equiv.swap x y i) x) := by
    by_cases he : i = x
    · simp [he,G.adj_comm y x]
    by_cases he' : i = y
    · simp [he',G.adj_comm y x]
    rw [Equiv.swap_apply_of_ne_of_ne he he']
    exact ⟨h₂ _ hi he he',(h₂ _ hi he he').symm⟩
  intro i hi j hj
  by_cases hix : i = x
  · rw [hix,Equiv.swap_apply_left,G.adj_comm x j,G.adj_comm y]
    exact (h₅ j hj).1
  by_cases hiy : i = y
  · rw [hiy,Equiv.swap_apply_right,G.adj_comm y j,G.adj_comm x]
    exact (h₅ j hj).2
  by_cases hjx : j = x
  · rw [hjx,Equiv.swap_apply_left]
    exact (h₅ i hi).1
  by_cases hjy : j = y
  · rw [hjy,Equiv.swap_apply_right]
    exact (h₅ i hi).2
  rw [Equiv.swap_apply_of_ne_of_ne hix hiy,Equiv.swap_apply_of_ne_of_ne hjx hjy]

private lemma Agree.regular_rest (he : Agree G H univ u)
    (hd : MatchDeck G H σ) (hx : LeafAt G u x) (hy : LeafAt H u y)
    (ht : Thick G (univ.erase u)) {d : ℕ}
    (hr : ∀ i ∈ (univ.erase u).erase x, (nbr G ((univ.erase u).erase x) i).card = d) :
    Nonempty (G ≃g H) := by
  obtain ⟨_,f,_,_,hf⟩ := agreement_parent hd he hx hy ht
  have hs := hf.regular_erase (mem_erase.mpr ⟨hx.ne.symm,mem_univ _⟩)
    (mem_erase.mpr ⟨hy.ne.symm,mem_univ _⟩) hr
  exact he.iso hx hy (unmark hs) (Equiv.swap_apply_left _ _) hs

end

/-! ## Transporting a section with all exterior vertices -/

section

omit [Fintype V] in
private lemma Sound.forward (h : Sound G A u) (hf : CopyPart G A H f) (hu : f u = u) :
    Sound H (A.image f) u := by
  refine ⟨by exact hu ▸ (mem_image_of_mem f h.1 : f u ∈ A.image f),?_⟩
  intro i hi hiu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [← hf.image.degree hj]
  exact h.2 _ hj (fun he => hiu ((congrArg f he).trans hu))

private lemma Sound.closed (h : Sound G A u) (hi : i ∈ A) (hne : i ≠ u)
    (hd : (G.neighborSet i).ncard ≤ 2) (he : G.Adj i j) : j ∈ A := by
  have hh := h.2 _ hi hne
  have h₁ : nbr G A i = nbr G univ i :=
    eq_of_subset_of_card_le (nbr_le _ _ (subset_univ _)) (by rw [nbr_all]; omega)
  have hj : j ∈ nbr G A i := by rw [h₁]; exact mem_filter.mpr ⟨mem_univ _,he⟩
  exact (mem_filter.mp hj).1

private lemma Aligned.complement (h : Aligned G H σ U u x) (hs : D ⊆ U) (i : V) :
    i ∈ Dᶜ ↔ i = u ∨ i = x ∨ i ∈ U \ D := by
  rw [mem_compl,mem_sdiff,h.part]
  have hi := fun he => (h.part i).mp (hs he)
  tauto

private lemma Aligned.total (h : Aligned G H σ U u x) (hx : x ∈ A)
    (hx' : ∀ i, G.Adj x i → i ∈ A) (hf : CopyPart G A H f) (he : f x = x) :
    ∀ i, H.Adj x i → i ∈ A.image f := by
  have h₁ : nbr G A x = nbr G univ x := Finset.Subset.antisymm
    (nbr_le _ _ (subset_univ _)) (fun _ hi => mem_filter.mpr
      ⟨hx' _ (mem_filter.mp hi).2,(mem_filter.mp hi).2⟩)
  have h₂ := hf.image.degree hx
  rw [h₁,nbr_all,h.deck.1,h.at_x,he] at h₂
  have h₃ : nbr H (A.image f) x = nbr H univ x :=
    eq_of_subset_of_card_le (nbr_le _ _ (subset_univ _)) (by rw [nbr_all,h₂])
  intro j hi
  have hj : j ∈ nbr H (A.image f) x := by rw [h₃]; exact mem_filter.mpr ⟨mem_univ _,hi⟩
  exact (mem_filter.mp hj).1

private lemma Aligned.select_section (h : Aligned G H σ U u x) (k : MaxThick G U D)
    (hl : Linked G (U \ D)) (ho : (U \ D).Nonempty)
    (hlo : ∀ i ∈ U \ D, (H.neighborSet i).ncard ≤ 2)
    (ha : A ⊂ D) (hs : Sound G (A ∪ Dᶜ) u)
    (ht : ∀ i ∈ D, G.Adj x i → i ∈ A) :
    ∃ B ⊂ D, A.card = B.card ∧ Sound H (B ∪ Dᶜ) u ∧
      ∀ i ∈ D, H.Adj x i → i ∈ B := by
  let Q := A ∪ Dᶜ
  have hq : Q ≠ univ := by
    intro he
    apply ha.2
    intro i hi
    exact (mem_union.mp (show i ∈ Q by rw [he]; simp)).resolve_right (mt mem_compl.mp (not_not.mpr hi))
  have hx : x ∈ Q := mem_union_right _ ((h.complement k.2.1 x).mpr (.inr (.inl rfl)))
  obtain ⟨f,hf,hu⟩ := h.deck.point_copy hs h.leaf.deg hq
  have hfx := h.parent hs.1 hx hf hu
  have hfu := hu.trans h.at_u
  have hf' : Sound H (Q.image f) u := hs.forward hf hfu
  have hall : ∀ i, H.Adj x i → i ∈ Q.image f := h.total hx (by
    intro i hi
    by_cases he : i ∈ D
    · exact mem_union_left _ (ht _ he hi)
    exact mem_union_right _ (mem_compl.mpr he)) hf hfx
  obtain ⟨v,hv,he⟩ := h.flip.out_mark (h.max_base k)
    ⟨Finset.Subset.refl _,fun _ _ _ hj _ => hj⟩ ho
  have ha' := hl (· ∈ Q.image f) v hv (hall _ he) (by
    intro i hi j hj hij hi'
    exact hf'.closed hi' ((h.part _).mp (mem_sdiff.mp hi).1).1 (hlo _ hi)
      ((h.shape (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1).mp hij))
  have hsu : Dᶜ ⊆ Q.image f := by
    intro i hi
    rcases (h.complement k.2.1 i).mp hi with e|e|hi
    · exact e.symm ▸ hf'.1
    · exact e.symm ▸ (mem_image.mpr ⟨x,hx,hfx⟩ : x ∈ Q.image f)
    exact ha' _ hi
  let B := Q.image f ∩ D
  have hb : B ⊆ D := inter_subset_right
  have eq : B ∪ Dᶜ = Q.image f := by
    refine Finset.Subset.antisymm (union_subset inter_subset_left hsu) ?_
    intro i hi
    by_cases hd : i ∈ D
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,hd⟩)
    exact mem_union_right _ (mem_compl.mpr hd)
  have hc := congrArg Finset.card eq
  rw [card_image_of_injective _ f.injective,card_union_of_disjoint
    (disjoint_compl_right.mono_left hb)] at hc
  dsimp [Q] at hc
  rw [card_union_of_disjoint (disjoint_compl_right.mono_left ha.1)] at hc
  refine ⟨B,⟨hb,fun hd => ?_⟩,by omega,by rwa [eq],fun _ hi he => mem_inter.mpr ⟨hall _ he,hi⟩⟩
  have h₁ := card_le_card hd
  have h₂ := card_lt_card ha
  omega

end

/-! ## Opening the cycle at an unoccupied interval -/

section

variable {a b : V}

omit [Fintype V] in
private lemma Linked.touch (h : Linked G A) (hbig : 2 ≤ A.card) (hi : i ∈ A) :
    ∃ j ∈ A, G.Adj i j := by
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ A, j ≠ i := by
    by_contra! hh
    have hh := card_le_card (show A ⊆ {i} from fun _ hi => mem_singleton.mpr (hh _ hi))
    rw [card_singleton] at hh
    omega
  obtain ⟨v,hv,w,hw,_,hvw⟩ := h.out (singleton_subset_iff.mpr hi) (mem_singleton_self _)
    hj (mt mem_singleton.mp hij)
  rw [mem_singleton.mp hv] at hvw
  exact ⟨_,hw,hvw⟩

omit [Fintype V] in
private lemma Round.leave (hr : Round G D) (ha : a ∈ D) (hb : b ∈ D) :
    ∃ T ⊂ D, a ∈ T ∧ b ∈ T ∧ Linked G T ∧
      ∀ i ∈ T, i ≠ a → i ≠ b → ∀ j ∈ D, G.Adj i j → j ∈ T := by
  let S := D \ {a,b}
  have hs : S ⊂ D :=
    ⟨sdiff_subset,fun h => (mem_sdiff.mp (h ha)).2 (mem_insert_self _ _)⟩
  obtain ⟨v,hv⟩ : S.Nonempty := by
    obtain ⟨v,hv,w,hw,hav,haw,hvw⟩ := hr.fork ha
    by_cases he : v = b
    · refine ⟨w,mem_sdiff.mpr ⟨hw,?_⟩⟩
      rw [mem_insert,mem_singleton]
      exact not_or.mpr ⟨haw.ne',fun h => hvw (he.trans h.symm)⟩
    exact ⟨v,mem_sdiff.mpr ⟨hv,by simp [hav.ne',he]⟩⟩
  obtain ⟨R,d,hp,hq⟩ := hr.piece hs hv
  have h₁ : a ∈ D \ R := mem_sdiff.mpr ⟨ha,fun hh =>
    (mem_sdiff.mp (hp.1 hh)).2 (mem_insert_self _ _)⟩
  have h₂ : b ∈ D \ R := mem_sdiff.mpr ⟨hb,fun hh =>
    (mem_sdiff.mp (hp.1 hh)).2 (mem_insert_of_mem (mem_singleton_self _))⟩
  obtain ⟨_,ht⟩ := hr.other ⟨hp.1.trans hs.1,fun hh => (mem_sdiff.mp h₁).2 (hh ha)⟩ hq h₁
  refine ⟨D \ R,⟨sdiff_subset,fun hh => (mem_sdiff.mp
    (hh (hs.1 hv))).2 hq.mem⟩,h₁,h₂,fun _ _ hi ht' h => ht.propagate h hi ht',?_⟩
  intro i hi hia hib j hj ha
  exact mem_sdiff.mpr ⟨hj,fun hr => (mem_sdiff.mp hi).2
    (hp.2 _ hr _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,by simp [hia,hib]⟩) ha.symm)⟩

private lemma Aligned.open_arc (h : Aligned G H σ U u x) (k : MaxThick G U D) (hr : Round G D)
    (hz : z ∈ D) (hw : b ∈ D) (hz' : z ≠ b)
    (he : Door G (insert x (U \ D)) z) (he' : Door G (insert x (U \ D)) b)
    (hc : ∀ i ∈ D, Door G (insert x (U \ D)) i → i = z ∨ i = b) :
    ∃ A ⊂ D, 2 ≤ A.card ∧ Sound G (A ∪ Dᶜ) u ∧ ∀ i ∈ D, G.Adj x i → i ∈ A := by
  obtain ⟨A,ha,hz₁,hb₁,hl,hcl⟩ := hr.leave hz hw
  have hbig : 2 ≤ A.card := one_lt_card.mpr ⟨_,hz₁,_,hb₁,hz'⟩
  have ht (i) (hi : i ∈ D) (hd : Door G (insert x (U \ D)) i) : i ∈ A := by
    rcases hc _ hi hd with rfl|rfl
    · exact hz₁
    exact hb₁
  have hm (i) (hi : i ∈ D) (hd : G.Adj x i) : i ∈ A := ht _ hi ⟨x,mem_insert_self _ _,hd⟩
  refine ⟨A,ha,hbig,⟨mem_union_right _ ((h.complement k.2.1 u).mpr (.inl rfl)),?_⟩,hm⟩
  intro i hi hiu
  by_cases hh : Door G (insert x (U \ D)) i ∧ i ∈ A
  · obtain ⟨⟨v,hv,hiv⟩,hi⟩ := hh
    have hv' : v ∈ Dᶜ := (h.complement k.2.1 v).mpr (.inr (mem_insert.mp hv))
    obtain ⟨w,hw,hiw⟩ := hl.touch hbig hi
    exact at_least_two (mem_union_right _ hv') (mem_union_left _ hw)
      (fun e => mem_compl.mp hv' (e.symm ▸ ha.1 hw)) hiv.symm hiw
  have hs : nbr G univ i ⊆ nbr G (A ∪ Dᶜ) i := by
    intro j hj
    have hij := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨?_,hij⟩
    by_cases hj' : j ∈ D
    swap
    · exact mem_union_right _ (mem_compl.mpr hj')
    apply mem_union_left
    rcases mem_union.mp hi with hi|hi
    · exact hcl _ hi (fun e => hh ⟨e.symm ▸ he,hi⟩) (fun e => hh ⟨e.symm ▸ he',hi⟩) _ hj' hij
    exact ht _ hj' ⟨i,mem_insert.mpr (((h.complement k.2.1 i).mp hi).resolve_left hiu),hij⟩
  exact (h.thick _ hiu).trans ((nbr_all _ _).ge.trans (card_le_card hs))

end

section

variable {a b : V}

private lemma Aligned.capped (h : Aligned G H σ U u x) (k : MaxThick G U D) (hr : Round G D)
    (he : ExitAt G U D z)
    (hc : ∀ i ∈ D, G.Adj x i → i = z ∨ i = b)
    (ha : A ⊂ D) (hb : 2 ≤ A.card) (hs : Sound G (A ∪ Dᶜ) u) :
    Linked G A ∧ z ∈ A ∧ b ∈ A ∧
      ∀ i ∈ A, (nbr G A i).card ≤ 1 ↔ i = z ∨ i = b := by
  have h₁ (i) (hi : i ∈ A) (hiz : i ≠ z) :
      nbr G (A ∪ Dᶜ) i ⊆ insert x (nbr G A i) := by
    intro j hj
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    rcases mem_union.mp hj with hj|hj
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hj,hij⟩)
    rcases (h.complement k.2.1 _).mp hj with rfl|rfl|hj
    · exact (h.no_leaf_edge (k.2.1 (ha.1 hi)) hij).elim
    · exact mem_insert_self _ _
    exact (hiz (he _ (ha.1 hi) _ hj hij)).elim
  have h₂ (i) (hi : i ∈ A) : 2 ≤ (nbr G (A ∪ Dᶜ) i).card :=
    hs.2 _ (mem_union_left _ hi) ((h.part _).mp (k.2.1 (ha.1 hi))).1
  apply hr.capped ha hb
  · intro i hi hne
    have hle := (h₂ _ hi).trans ((card_le_card (h₁ i hi hne)).trans (card_insert_le _ _))
    omega
  intro i hi hsmall
  by_cases he' : i = z
  · exact .inl he'
  apply hc _ (ha.1 hi)
  by_contra hn
  have h₃ : nbr G (A ∪ Dᶜ) i ⊆ nbr G A i := by
    intro j hj
    exact (mem_insert.mp (h₁ i hi he' hj)).resolve_left
      (fun e => hn (e ▸ (mem_filter.mp hj).2.symm))
  have := (h₂ i hi).trans (card_le_card h₃)
  omega

private lemma Aligned.attach_fixed (h : Aligned G H σ U u x) (k : MaxThick G U D)
    (he : ExitAt G U D z) (hf : Moves G D H D f) (hz : f z = z)
    (hlo : ∀ i ∈ U \ D, (G.neighborSet i).ncard ≤ 2)
    (hd : ∀ i ∈ D, G.Adj x i → H.Adj x (f i)) : Nonempty (G ≃g H) := by
  refine h.deck.refit hf (g := Equiv.refl V) (fun _ => Iff.rfl) ?_ ?_
  · intro i hi j hj hij
    change H.Adj i j
    by_cases hi' : i = x
    · subst i
      by_cases hj' : j = u
      · subst j
        exact h.leaf'.edge.symm
      have hs := mem_sdiff.mpr ⟨(h.part _).mpr ⟨hj',hij.ne'⟩,hj⟩
      exact h.low (mem_sdiff.mp hs).1 (hlo _ hs) hij
    by_cases hj' : j = x
    · subst j
      by_cases hiu : i = u
      · subst i
        exact h.leaf'.edge
      have hs := mem_sdiff.mpr ⟨(h.part _).mpr ⟨hiu,hi'⟩,hi⟩
      exact (h.low (mem_sdiff.mp hs).1 (hlo _ hs) hij.symm).symm
    exact (h.agree _ (mem_univ _) hi' _ (mem_univ _) hj').mp hij
  intro i hi j hj hij
  change H.Adj (f i) j
  by_cases hj' : j = x
  · subst j
    exact (hd i hi hij.symm).symm
  have hju : j ≠ u := fun e => h.no_leaf_edge (k.2.1 hi) (e ▸ hij)
  have h₁ := (h.part _).mpr ⟨hju,hj'⟩
  have h₂ : f i = i := by rw [he _ hi _ (mem_sdiff.mpr ⟨h₁,hj⟩) hij,hz]
  rw [h₂]
  exact (h.shape (k.2.1 hi) h₁).mp hij

private lemma Aligned.find_other (h : Aligned G H σ U u x) (k : MaxThick G U D) (hr : Round G D)
    (he : ExitAt G U D z) (ha : A ⊂ D) (hb : 2 ≤ A.card)
    (hs : Sound G (A ∪ Dᶜ) u) : ∃ i ∈ D, i ≠ z ∧ G.Adj x i := by
  by_contra! hn
  obtain ⟨hl,hz',_,h'⟩ := h.capped (b := z) k hr he (by
    intro i hi he
    exact .inl (Classical.byContradiction fun h' => hn _ hi h' he)) ha hb hs
  obtain ⟨S,d,hp,hq⟩ := hr.piece ha hz'
  have heq := Finset.Subset.antisymm hp.1 (hl.within hp (Finset.Subset.refl _) hz' hq.mem)
  subst S
  obtain ⟨i,hi,he⟩ := hl.touch hb hz'
  obtain ⟨j,hj,l,h₁,hne,h₂,h₃⟩ :=
    two_ends hq (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩)
  exact hne ((((h' _ hj).mp h₂).elim id id).trans (((h' _ h₁).mp h₃).elim id id).symm)

private lemma Aligned.gate_list (h : Aligned G H σ U u x) (k : MaxThick G U D) (hr : Round G D)
    (hn : ¬ HasK4Minor G) (hz : z ∈ D) (he : Door G (insert x (U \ D)) z)
    (ha : a ∈ D) (ha' : a ≠ z) (hxa : G.Adj x a) :
    ∀ i ∈ D, G.Adj x i → i = z ∨ i = a :=
  fun _ hi hi' => h.entrances k hr hn hz ha ha'.symm he
    ⟨x,mem_insert_self _ _,hxa⟩ _ hi ⟨x,mem_insert_self _ _,hi'⟩

end

/-! ## Reconstruction with a unicyclic remainder -/

section

variable {a b : V} {p : V → V} {r : V → T}

private lemma Aligned.exit_base (h : Aligned G H σ U u x) (hs : D ⊆ U)
    (he : ExitAt G U D z) : ExitAt H U D z := fun i hi j hj h' =>
  he i hi j hj ((h.shape (hs hi) (mem_sdiff.mp hj).1).mpr h')

private lemma Aligned.same_ends (h : Aligned G H σ U u x) (k : MaxThick G U D)
    (hr : Round G D) (he : ExitAt G U D z)
    (ha : A ⊂ D) (h₁ : 2 ≤ A.card) (h₂ : Sound G (A ∪ Dᶜ) u)
    (hb : B ⊂ D) (h₃ : A.card = B.card) (h₄ : Sound H (B ∪ Dᶜ) u)
    (h₅ : ∀ i ∈ D, G.Adj x i → i = z ∨ i = a)
    (h₆ : ∀ i ∈ D, H.Adj x i → i = z ∨ i = b) (hne : a ≠ z) :
    ∃ f, Moves G D H D f ∧ f z = z ∧ f a = b := by
  obtain ⟨hl,hz,ha',ht⟩ := h.capped k hr he h₅ ha h₁ h₂
  obtain ⟨hl',hz',_,ht'⟩ := h.flip.capped (h.max_base k) (h.round_base k.2.1 hr)
    (h.exit_base k.2.1 he) h₆ hb (h₃ ▸ h₁) h₄
  have hB : Linked G B := fun P _ hi hp hs => hl' P _ hi hp
    (fun _ hi _ hj he => hs _ hi _ hj ((h.shape (k.2.1 (hb.1 hi)) (k.2.1 (hb.1 hj))).mpr he))
  have heq (i) (hi : i ∈ B) : (nbr G B i).card = (nbr H B i).card :=
    (h.in_place (hb.1.trans k.2.1)).degree hi
  obtain ⟨f,hf,hf',hfz⟩ := hr.equal_sections ha hb hl hB hz hz'
    ((ht _ hz).mpr (.inl rfl))
    (by rw [heq z hz']; exact (ht' _ hz').mpr (.inl rfl)) h₃
  have hlow := (ht' _ ((hf'.mem _).mp ha')).mp (by
    rw [← heq _ ((hf'.mem _).mp ha'),← hf'.degree ha']
    exact (ht _ ha').mpr (.inr rfl))
  exact ⟨f,h.on_base k.2.1 hf,hfz,hlow.resolve_left (by rw [← hfz]; exact f.injective.ne hne)⟩

private lemma Aligned.one_door (h : Aligned G H σ U u x) (k : MaxThick G U D)
    (hl : Linked G U) (hr : Round G D) (hn : ¬ HasK4Minor G) (hn' : ¬ HasK4Minor H)
    (hz : z ∈ D) (he : ExitAt G U D z) (hv : i ∈ U \ D) (hzv : G.Adj z i)
    (ha : a ∈ D) (ha' : a ≠ z) (hxa : G.Adj x a) : Nonempty (G ≃g H) := by
  by_contra hno
  have hno' : ¬ Nonempty (H ≃g G) := fun ⟨e⟩ => hno ⟨e.symm⟩
  have k' := h.max_base k
  have hr' := h.round_base k.2.1 hr
  have he' := h.exit_base k.2.1 he
  have hg := maximal_trunk k.1 k.2.1 k.2.2 hz he
  have hh := maximal_trunk k'.1 k'.2.1 k'.2.2 hz he'
  have h₁ := h.outer_low hl hg hno
  have h₂ := h.flip.outer_low (h.link_base hl) hh hno'
  have h₃ : Door G (insert x (U \ D)) z := ⟨_,mem_insert_of_mem hv,hzv.symm⟩
  have h₄ : Door H (insert x (U \ D)) z :=
    ⟨_,mem_insert_of_mem hv,((h.shape (k.2.1 hz) (mem_sdiff.mp hv).1).mp hzv).symm⟩
  have h₅ : Door G (insert x (U \ D)) a := ⟨_,mem_insert_self _ _,hxa⟩
  obtain ⟨A,hA,hbig,hs,hm⟩ := h.open_arc k hr hz ha ha'.symm h₃ h₅
    (h.entrances k hr hn hz ha ha'.symm h₃ h₅)
  obtain ⟨B,hB,hcard,hs',_⟩ := h.select_section k (h.out_link hl hg hno)
    ⟨_,hv⟩ h₂ hA hs hm
  obtain ⟨b,hb,hb',hxb⟩ := h.flip.find_other k' hr' he' hB (hcard ▸ hbig) hs'
  have h₆ := h.gate_list k hr hn hz h₃ ha ha' hxa
  have h₇ := h.flip.gate_list k' hr' hn' hz h₄ hb hb' hxb
  obtain ⟨f,hf,hfz,hfa⟩ := h.same_ends k hr he hA hbig hs hB hcard hs' h₆ h₇ ha'
  by_cases hhx : G.Adj x z → H.Adj x z
  · apply hno
    apply h.attach_fixed k he hf hfz h₁
    intro i hi he
    rcases h₆ _ hi he with e|e
    · rw [e,hfz]
      exact hhx (e ▸ he)
    rwa [e,hfa]
  apply hno'
  refine h.flip.attach_fixed k' he' hf.inverse (f.symm_apply_eq.mpr hfz.symm) h₂ ?_
  intro i hi hi'
  rcases h₇ _ hi hi' with e|e
  · exact (hhx (fun _ => e ▸ hi')).elim
  rwa [e,← hfa,f.symm_apply_apply]

private lemma Aligned.cycle_rest (h : Aligned G H σ U u x) (g : Crown G U D p r)
    (hl : Linked G U) (hr : Round G D)
    (hn : ¬ HasK4Minor G) (hn' : ¬ HasK4Minor H) (hne : D ≠ U) :
    Nonempty (G ≃g H) := by
  obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ U ⊆ D from
    fun he => hne (Finset.Subset.antisymm g.sub he))
  have hz := g.proj _ hi
  obtain ⟨v,hv,hzv⟩ := g.sector_edge hl (mem_sdiff.mpr ⟨hi,hi'⟩)
  by_cases he : ExitAt G U D (p i)
  swap
  · unfold ExitAt at he
    push Not at he
    obtain ⟨w,hw,j,hj,hj',hw'⟩ := he
    exact h.join_sides g hl hr hn hw hz hw' ⟨j,hj,hj'⟩ ⟨v,hv,hzv⟩
  have k := g.max_thick
  by_cases ht : ∃ a ∈ D, a ≠ p i ∧ G.Adj x a
  · obtain ⟨a,ha,ha',hxa⟩ := ht
    exact h.one_door k hl hr hn hn' hz he hv hzv ha ha' hxa
  have hr' := h.round_base k.2.1 hr
  have k' := h.max_base k
  have he' := h.exit_base k.2.1 he
  have hzv' := (h.shape (g.sub hz) (mem_sdiff.mp hv).1).mp hzv
  by_cases ht' : ∃ a ∈ D, a ≠ p i ∧ H.Adj x a
  · obtain ⟨a,ha,ha',hxa⟩ := ht'
    exact ⟨(h.flip.one_door k' (h.link_base hl) hr' hn' hn hz he' hv hzv' ha ha' hxa).some.symm⟩
  by_contra hno
  by_cases h₁ : G.Adj x (p i) → H.Adj x (p i)
  · have hlow := h.outer_low hl (maximal_trunk k.1 k.2.1 k.2.2 hz he) hno
    apply hno
    apply h.attach_fixed k he (h.in_place k.2.1) rfl hlow
    intro j hj hxj
    have hji : j = p i := Classical.byContradiction fun e => ht ⟨j,hj,e,hxj⟩
    subst j
    exact h₁ hxj
  have hno' : ¬ Nonempty (H ≃g G) := fun ⟨e⟩ => hno ⟨e.symm⟩
  have hlow := h.flip.outer_low (h.link_base hl)
    (maximal_trunk k'.1 k'.2.1 k'.2.2 hz he') hno'
  apply hno'
  apply h.flip.attach_fixed k' he' (h.flip.in_place k'.2.1) rfl hlow
  intro j hj hxj
  have hji : j = p i := Classical.byContradiction fun e => ht' ⟨j,hj,e,hxj⟩
  exact (h₁ (fun _ => hji ▸ hxj)).elim

end

/-! ## Counting edges after removal of the support -/

section

variable {p : V → V} {r : V → T}

omit [Fintype V] in
private lemma Forest.linked (g : Forest G U D p r) (hl : Linked G U) : Linked G D := by
  intro P i hi hpi hs j hj
  have h := hl (fun i => P (p i)) i (g.sub hi) (by rwa [g.fix _ hi]) (by
    intro v hv w hw he hp
    by_cases hh : p v = p w
    · rwa [← hh]
    obtain ⟨h₁,h₂⟩ := g.apart _ hv _ hw he hh
    rw [g.fix _ h₁] at hp
    rw [g.fix _ h₂]
    exact hs _ h₁ _ h₂ he hp) j (g.sub hj)
  rwa [g.fix _ hj] at h

omit [Fintype V] in
private lemma deg_erase_sum (G : SimpleGraph V) (hx : x ∈ D) :
    (∑ i ∈ D.erase x, (nbr G (D.erase x) i).card) + 2 * (nbr G D x).card =
      ∑ i ∈ D, (nbr G D i).card := by
  have h₁ := erase_sum G hx
  have h₂ := sum_erase_add D (fun i => (nbr G D i).card) hx
  omega

omit [Fintype V] in
private lemma Linked.sparse_core (hl : Linked G U)
    (hs : (∑ i ∈ U, (nbr G U i).card) ≤ 2 * U.card) :
    (∃ y a, Fits G U y a) ∨ ∃ D p r, Crown G U D p r ∧ Round G D := by
  suffices ∀ m : ℕ, ∀ {D p r}, D.card = m → Forest G U D p r →
      (∑ i ∈ D, (nbr G D i).card) ≤ 2 * D.card →
      (∃ y a, Fits G U y a) ∨ ∃ D p r, Crown G U D p r ∧ Round G D from
    this _ rfl (forest_first G U) hs
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro D p r hD g hd
    have hconn := g.linked hl
    by_cases ht : Thick G D
    · refine .inr ⟨D,p,r,⟨g,ht⟩,⟨?_,?_⟩⟩
      · intro i hi
        apply le_antisymm _ (ht i hi)
        by_contra! hh
        have hle := Finset.sum_lt_sum (s := D) (f := fun _ => 2)
          (g := fun i => (nbr G D i).card) ht ⟨i,hi,hh⟩
        rw [sum_const,smul_eq_mul] at hle
        omega
      · rintro A ha ⟨i,hi⟩ hh j hj
        exact hconn (· ∈ A) i (ha hi) hi (fun _ _ _ hv he hu => hh _ hu _ hv he) _ hj
    unfold Thick at ht
    push Not at ht
    obtain ⟨y,hy,hy'⟩ := ht
    by_cases hh : ∀ i ∈ D, i = y
    · have he : cell U p y = U :=
        Finset.Subset.antisymm cell_sub fun _ hi => in_cell.mpr ⟨hi,hh _ (g.proj _ hi)⟩
      exact .inl ⟨y,r y,he ▸ g.fits y hy⟩
    push Not at hh
    obtain ⟨v,hv,hv'⟩ := hh
    obtain ⟨i,hi,j,hj,_,hij⟩ := hconn.out (singleton_subset_iff.mpr hy)
      (mem_singleton_self _) hv (mt mem_singleton.mp hv')
    rw [mem_singleton.mp hi] at hij
    have hj' : j ∈ nbr G D y := mem_filter.mpr ⟨hj,hij⟩
    have hdeg := card_pos.mpr (show (nbr G D y).Nonempty from ⟨_,hj'⟩)
    obtain ⟨q,s,g'⟩ := g.absorb hj hy hij.symm (fun _ hi ha =>
      card_le_one_iff.mp (by omega : (nbr G D y).card ≤ 1) (mem_filter.mpr ⟨hi,ha.symm⟩) hj')
    apply ih _ (by rw [← hD]; exact card_erase_lt_of_mem hy) rfl g'
    have := deg_erase_sum G hy
    have := card_erase_add_one hy
    omega

private lemma LeafAt.remaining (h : LeafAt G u x)
    (hs : G.edgeSet.ncard + 2 ≤ Fintype.card V + (G.neighborSet x).ncard) :
    (∑ i ∈ (univ.erase u).erase x, (nbr G ((univ.erase u).erase x) i).card) ≤
      2 * ((univ.erase u).erase x).card := by
  have hx : x ∈ (univ : Finset V).erase u := mem_erase.mpr ⟨h.ne.symm,mem_univ _⟩
  have h₁ := deg_erase_sum G (mem_univ u)
  simp only [nbr_all,h.deg,sum_deg] at h₁
  have h₂ := deg_erase_sum G hx
  have h₃ := degree_stripped h x
  have h₄ := card_erase_add_one hx
  have h₅ := card_erase_add_one (mem_univ u)
  rw [card_univ] at h₅
  rw [if_pos rfl] at h₃
  omega

omit [Fintype V] in
private lemma image_all {W : Type} [Fintype W] (t : V → W) (h : ∀ v, ∃ i ∈ U, t i = v) :
    U.image t = univ :=
  eq_univ_of_forall fun v => mem_image.mpr (h v)

omit [Fintype V] in
private lemma Fits.real_tree {d : T} (hp : Fits G U x d) (hl : Linked G U) :
    (G.induce (↑U : Set V)).IsTree := by
  let t : V → (↑U : Set V) := fun v => if hv : v ∈ U then ⟨v,hv⟩ else ⟨x,hp.mem⟩
  have hv (i) (hi : i ∈ U) : (t i).val = i := by simp [t,hi]
  have hh := hp.image (G.induce (↑U : Set V)) t (fun i hi j hj he =>
    (hv _ hi).symm.trans ((congrArg Subtype.val he).trans (hv _ hj)))
    (by
      intro i hi j hj
      change G.Adj (t i).val (t j).val ↔ _
      rw [hv _ hi,hv _ hj])
  have he := image_all (U := U) t (fun i => ⟨i.val,i.property,Subtype.ext (hv _ i.property)⟩)
  rw [he] at hh
  exact hh.tree (hl.connected hp.mem)

end

/-! ## Single leaves and the edge bound -/

section

private lemma outside_connected :
    {i : V | i ≠ u ∧ i ≠ x} = (↑(((univ : Finset V).erase u).erase x) : Set V) := by
  ext
  simp

private lemma MatchDeck.support_surplus (h : MatchDeck G H σ)
    (hn : ¬ HasK4Minor G) (hn' : ¬ HasK4Minor H)
    (hu : LeafAt G u x) (ht : Thick G (univ.erase u))
    (hs : (G.induce {i | i ≠ u ∧ i ≠ x}).Connected)
    (hno : ¬ Nonempty (G ≃g H)) :
    Fintype.card V + (G.neighborSet x).ncard < G.edgeSet.ncard + 2 := by
  by_contra! hle
  let U := ((univ : Finset V).erase u).erase x
  rw [outside_connected] at hs
  have hl : Linked G U := connected_linked hs
  obtain ⟨K,τ,⟨e⟩,hd,he,ha⟩ := h.normalize u
  have hk : ¬ Nonempty (G ≃g K) := fun ⟨f⟩ => hno ⟨f.trans e⟩
  obtain ⟨y,hy⟩ := exists_parent (G := K) (u := u)
    (by rw [← he,← hd.1]; exact hu.deg)
  rcases hl.sparse_core (hu.remaining hle) with ⟨v,a,hp⟩|⟨D,p,r,g,hr⟩
  · apply hk
    apply ha.spider hd hu hy ht
    rw [outside_connected]
    exact hp.real_tree hl
  by_cases hDU : D = U
  · rw [hDU] at hr
    exact hk (ha.regular_rest hd hu hy ht hr.two)
  obtain ⟨L,ρ,⟨f⟩,hd'⟩ := h.pin_support hu (min_of_thick ht)
  have hL : ¬ HasK4Minor L := fun h => hn' (b1_minor_of_embedding f.toEmbedding h)
  obtain ⟨t⟩ := hd'.cycle_rest g hl hr hn hL hDU
  exact hno ⟨t.trans f⟩

theorem support_reconstruction (hn : 5 ≤ Fintype.card V)
    (hg : G.Connected) (hd : SameDeck G H)
    (hk : ¬ HasK4Minor G) (hk' : ¬ HasK4Minor H)
    (hu : ∀ i, G.Adj u i ↔ i = x)
    (ht : ∀ i ≠ u, 2 ≤ ((univ.erase u).filter (G.Adj i)).card)
    (hs : G.edgeSet.ncard + 2 ≤ Fintype.card V + (G.neighborSet x).ncard) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ,h⟩ := match_deck (by omega) hd
  have hl : LeafAt G u x := hu
  have hth : Thick G (univ.erase u) := fun i hi => ht _ (mem_erase.mp hi).1
  by_contra hno
  have hh : (G.induce {i | i ≠ u ∧ i ≠ x}).Connected :=
    Classical.byContradiction (fun he =>
      hno (h.support_cut (by omega) hg hl.deg hl.edge (min_of_thick hth) he))
  exact (h.support_surplus hk hk' hl hth hh hno).not_ge hs

end

section

/-- A connected graph without a K4 minor and with exactly one leaf is
reconstructible if deletion of the support leaves at most one independent
cycle, or if the graph itself has at most two independent cycles. -/
theorem unique_leaf_reconstruction (hn : 5 ≤ Fintype.card V)
    (hg : G.Connected) (hk : ¬ HasK4Minor G) (hd : SameDeck G H)
    (hu : (G.neighborSet u).ncard = 1) (hx : G.Adj u x)
    (ho : ∀ v, (G.neighborSet v).ncard = 1 → v = u)
    (hs : G.edgeSet.ncard + 2 ≤ Fintype.card V + max 3 (G.neighborSet x).ncard) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ,h⟩ := id hd
  have hh : H.Connected := conn_of_conn (by omega) σ.symm
    (fun i => by
      obtain ⟨e⟩ := h (σ.symm i)
      rw [σ.apply_symm_apply] at e
      exact ⟨e.symm⟩) hg
  have hn' : 3 ≤ Fintype.card V := by omega
  have he : (H.neighborSet (σ u)).ncard = 1 := (deg_eq hn' σ h u).symm.trans hu
  obtain ⟨_,he'⟩ := exists_parent he
  have hk' := b1_recognise hk σ h (σ u) (fun a b ha hb => ((he' a).mp ha).trans ((he' b).mp hb).symm)
  by_contra hno
  obtain ⟨C,_,p,_,r,_,g,_,_,_,_,_,hh'⟩ :=
    residual hn hd hg hh ⟨_,hu⟩ hno
  rcases hh' with ⟨a,_,ha,_,ha',_⟩|⟨⟨i,hi,j,hj,hij,hi',hj'⟩,_⟩
  · obtain ⟨v,hv,hv'⟩ := g.single_core ha ha'
    have he := ho v hv'.deg
    subst v
    have hax := (hv' x).mp hx
    subst a
    have ht : Thick G (univ.erase u) := hv ▸ g.thick
    have h₁ := ht x (mem_erase.mpr ⟨hx.ne',mem_univ _⟩)
    have h₂ := degree_stripped hv' x
    rw [if_pos rfl] at h₂
    exact hno (support_reconstruction hn hg hd hk hk' hv'
      (fun _ hi => ht _ (mem_erase.mpr ⟨hi,mem_univ _⟩)) (by omega))
  obtain ⟨v,_,hv,hv'⟩ := g.has_leaf hi hi'
  obtain ⟨w,_,hw,hw'⟩ := g.has_leaf hj hj'
  rw [nbr_all] at hv hw
  exact hij (hv'.symm.trans ((congrArg p ((ho _ hv).trans (ho _ hw).symm)).trans hw'))

end

/-! ## Bounding the order of the graph by the occupied sites -/

section

variable {p q : V → V} {r s : V → T}

omit [Fintype V] in
private lemma lower_sum (M : Finset V) (u : V → ℕ) :
    2 * (∑ i ∈ M, (M.filter fun j => u j < u i).card) + M.card ≤ M.card * M.card := by
  let L := fun i => ∑ j ∈ M, if u j < u i then 1 else 0
  let R := fun i => ∑ j ∈ M, if u i < u j then 1 else 0
  have heq : ∑ i ∈ M, L i = ∑ i ∈ M, R i := by unfold L R; rw [sum_comm]
  have hl : ∀ i ∈ M, L i + R i + 1 ≤ M.card := by
    intro i hi
    have h₁ : 1 = ∑ j ∈ M, if i = j then 1 else 0 := by simp [hi]
    dsimp [L,R]
    conv => lhs; rhs; rw [h₁]
    rw [← sum_add_distrib,← sum_add_distrib]
    have h₂ : M.card = ∑ _ ∈ M, (1 : ℕ) := by simp
    conv => rhs; rw [h₂]
    apply Finset.sum_le_sum
    intro j _
    by_cases he : i = j
    · simp [he]
    split_ifs <;> omega
  have h := Finset.sum_le_sum hl
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    sum_const,smul_eq_mul,← heq,← two_mul] at h
  simpa only [L,Finset.card_filter] using h

omit [Fintype V] in
private lemma Exchange.rank (ex : Exchange G C r H D s)
    (h₁ : Lowers G C r H D s) (h₂ : Lowers H D s G C r)
    (hm : Many C r) (hn : Many D s) (hi : i ∈ occupied C r) :
    mass (r i) ≤ ((occupied C r).filter fun j => mass (r j) < mass (r i)).card + 2 := by
  let U := (occupied C r).filter (fun j => mass (r j) < mass (r i))
  have hsub : Finset.Ico 2 (mass (r i)) ⊆ U.image (fun j => mass (r j)) := by
    intro n hn'
    obtain ⟨hp,ht⟩ := mem_Ico.mp hn'
    obtain ⟨j,hj,_,hj'⟩ := ex.chain h₁ h₂ hm hn (occ_sub hi) (n := n) (by omega) ht.le
    have hh : r j ≠ tip := by
      intro he
      rw [he,mass_tip] at hj'
      omega
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨occ_mem.mpr ⟨hj,hh⟩,hj'.trans_lt ht⟩,hj'⟩
  have hle : (Finset.Ico 2 (mass (r i))).card ≤ U.card := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Ico] at hle
  change mass (r i) ≤ U.card + 2
  omega

private lemma Crown.population (h : MatchDeck G H σ) (g : Crown G univ C p r)
    (k : Crown H univ D q s) (ex : Exchange G C r H D s)
    (hm : Many C r) (hn : Many D s) :
    let M := C.filter fun x => ∃ v ∉ C, G.Adj x v
    2 * Fintype.card V ≤ 2 * C.card + M.card * (M.card + 1) := by
  have hsum : ∑ i ∈ C, mass (r i) = Fintype.card V := by
    have he := Finset.sum_fiberwise_of_maps_to g.proj (fun _ => (1 : ℕ))
    rw [← sum_congr (s₁ := C) rfl (fun i hi => (g.fits _ hi).card)]
    simpa [cell] using he
  have h₁ := Finset.sum_le_sum (s := occupied C r)
    (fun i hi => ex.rank (h.lowers g k) (h.symm.lowers k g) hm hn hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h₁
  have h₂ := lower_sum (occupied C r) (fun i => mass (r i))
  have h₃ := sum_sdiff (f := fun i => mass (r i)) (occ_sub (C := C) (r := r))
  have h₄ := card_sdiff_add_card_eq_card (occ_sub (C := C) (r := r))
  have h₅ : ∑ i ∈ C \ occupied C r, mass (r i) = (C \ occupied C r).card := by
    have h₆ (i) (hi : i ∈ C \ occupied C r) : mass (r i) = 1 := by
      obtain ⟨hi,hh⟩ := mem_sdiff.mp hi
      have he : r i = tip := Classical.byContradiction fun he => hh (occ_mem.mpr ⟨hi,he⟩)
      rw [he,mass_tip]
    rw [sum_congr rfl h₆]
    simp
  dsimp only
  rw [g.active_eq,Nat.mul_add,Nat.mul_one]
  omega

end

/-! ## Restrictions on the connected remainder -/

section

private lemma MatchDeck.narrow (h : MatchDeck G H σ) (hV : 5 ≤ Fintype.card V)
    (hu : LeafAt G u x) (ht : Thick G (univ.erase u))
    (hs : (G.induce {i | i ≠ u ∧ i ≠ x}).Connected) (hno : ¬ Nonempty (G ≃g H)) :
    let S := ((univ : Finset V).erase u).erase x
    ∀ D ⊆ S, (∀ i ∈ D, 2 ≤ (D.filter (G.Adj i)).card) →
      (∀ B ⊆ S, (∀ i ∈ B, 2 ≤ (B.filter (G.Adj i)).card) → B ⊆ D) →
      ∀ z ∈ D, (∀ i ∈ D, ∀ j ∈ S \ D, G.Adj i j → i = z) →
       (S \ D).card ≤ 2 ∧ ∀ i ∈ S \ D, (G.neighborSet i).ncard = 2 := by
  intro S D hd hk hm z hz he
  obtain ⟨K,τ,⟨e⟩,h'⟩ := h.pin_support hu (min_of_thick ht)
  rw [outside_connected] at hs
  exact h'.short (connected_linked hs) (maximal_trunk hk hd hm hz he)
    (fun ⟨f⟩ => hno ⟨f.trans e⟩) hV

end

/-! ## Completing an omitted path of degree-two vertices -/

section

variable {a b : V}

private lemma global_linked (h : G.Connected) : Linked G univ := by
  intro P i _ hp hs j _
  by_contra hn
  obtain ⟨p⟩ := h.preconnected i j
  obtain ⟨v,hv,w,hw,he⟩ := PartialTwoTree.walk_crosses_set {i | P i} p hp hn
  exact hw (hs _ (mem_univ _) _ (mem_univ _) he hv)

private lemma total_neighbors (G : SimpleGraph V) (A : Finset V) (i : V) :
    (nbr G A i).card + (nbr G Aᶜ i).card = (G.neighborSet i).ncard := by
  have he : nbr G A i ∪ nbr G Aᶜ i = nbr G univ i := by
    ext v
    simp only [nbr,mem_union,mem_filter,mem_compl,mem_univ]
    tauto
  have hd : Disjoint (nbr G A i) (nbr G Aᶜ i) :=
    disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint hd,he,nbr_all]

private lemma MatchDeck.relabel (h : MatchDeck G H σ) (f : V ≃ V) :
    MatchDeck G (H.comap f) (σ.trans f.symm) := by
  let e : H.comap f ≃g H := ⟨f,fun {_ _} => Iff.rfl⟩
  constructor
  · intro i
    have he := PartialTwoTree.theory_card_ncard_iso e (f.symm (σ i))
    change (H.neighborSet (f (f.symm (σ i)))).ncard = _ at he
    rw [f.apply_symm_apply] at he
    exact (h.1 i).trans he
  intro v
  obtain ⟨g,hg,hk⟩ := h.2 v
  refine ⟨g.trans f.symm,congrArg f.symm hg,?_⟩
  intro i hi he j hj he'
  change G.Adj i j ↔ H.Adj (f (f.symm (g i))) (f (f.symm (g j)))
  rw [f.apply_symm_apply,f.apply_symm_apply]
  exact hk _ hi he _ hj he'

private lemma thick_forces (hg : G.Connected) (hA : A.Nonempty)
    (ht : ∀ i ∉ A, (G.neighborSet i).ncard = 2)
    (hd : D ⊆ Aᶜ) (hc : Thick G D) : D = ∅ := by
  by_contra hn
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨a,ha⟩ := hA
  obtain ⟨j,hj,k,_,hk,he⟩ := (global_linked hg).out (subset_univ _) hi (mem_univ a)
    (fun he => mem_compl.mp (hd he) ha)
  have hs : nbr G D j ⊂ nbr G univ j :=
    ⟨nbr_le _ _ (subset_univ _),fun h => hk (mem_filter.mp
      (h (mem_filter.mpr ⟨mem_univ _,he⟩))).1⟩
  have hlt := card_lt_card hs
  rw [nbr_all,ht _ (mem_compl.mp (hd hj))] at hlt
  exact (hc _ hj).not_gt hlt

private lemma complement_rod_piece (hg : G.Connected) (hA : A.Nonempty)
    (ht : ∀ i ∉ A, (G.neighborSet i).ncard = 2)
    (hp : Piece G B Aᶜ) (hl : Linked G B) (hi : i ∈ B) :
    (∃ d, Fits G B i d) ∧ across G B A = 2 := by
  have hdeg (v) (hv : v ∈ B) : (nbr G B v).card + (nbr G A v).card = 2 := by
    rw [← hp.internal hv,add_comm,total_neighbors,ht _ (mem_compl.mp (hp.1 hv))]
  have hsum : (∑ i ∈ B, (nbr G B i).card) + across G B A = 2 * B.card := by
    rw [across,← sum_add_distrib,sum_congr rfl hdeg,sum_const,smul_eq_mul,mul_comm]
  rcases hl.sparse_core (by omega) with ⟨v,d,hf⟩|⟨D,p,r,k,_⟩
  · have := hf.sum_degree
    exact ⟨hf.reroot hi,by omega⟩
  have hh := thick_forces hg hA ht (k.sub.trans hp.1) k.thick
  exact (notMem_empty (p i) (hh ▸ k.proj i hi)).elim

private lemma complement_rod (hg : G.Connected) (hA : A.Nonempty)
    (ht : ∀ i ∉ A, (G.neighborSet i).ncard = 2) (hc : across G Aᶜ A = 2)
    (hi : i ∉ A) (hx : x ∈ A) (he : G.Adj i x) :
    Fits G Aᶜ i (rod (Aᶜ).card) := by
  obtain ⟨B,hb,hl,hp⟩ := component_at G (mem_compl.mpr hi)
  obtain ⟨⟨d,hf⟩,hac⟩ := complement_rod_piece hg hA ht hp hl hb
  have heq : Aᶜ = B := by
    refine Finset.Subset.antisymm ?_ hp.1
    by_contra hn
    obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
    let R := Aᶜ \ B
    have hq : Piece G R Aᶜ := ⟨sdiff_subset,fun _ hu _ hw ha =>
      mem_sdiff.mpr ⟨hw,fun he => (mem_sdiff.mp hu).2 (hp.2 _ he _ (mem_sdiff.mp hu).1 ha.symm)⟩⟩
    obtain ⟨j,hj,w,_,hw,hjw⟩ := (global_linked hg).out (subset_univ R)
      (mem_sdiff.mpr ⟨hv,hv'⟩) (mem_univ x)
      (fun hh => mem_compl.mp (hq.1 hh) hx)
    have hw' : w ∈ A := Classical.byContradiction fun ne =>
      hw (hq.2 _ hj _ (mem_compl.mpr ne) hjw)
    have hpos : 0 < across G R A := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j,hj,card_pos.mpr ⟨w,mem_filter.mpr ⟨hw',hjw⟩⟩⟩
    have hs : across G R A + across G B A = across G Aᶜ A :=
      Finset.sum_sdiff hp.1
    omega
  have h₁ : Thin G B i := fun v hv _ =>
    (card_le_card (nbr_le _ v (subset_univ _))).trans
      ((nbr_all G v).trans (ht _ (mem_compl.mp (hp.1 hv)))).le
  have ha : 0 < (nbr G A i).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  have h₂ := total_neighbors G A i
  rw [ht _ hi,heq] at h₂
  rw [heq,hf.card,hf.rod_eq h₁ (by omega)]
  exact hf

end

section

variable {a b : V}

private lemma MatchDeck.eq_deg_of_le (h : MatchDeck G H σ)
    (hle : ∀ i, (G.neighborSet i).ncard ≤ (H.neighborSet i).ncard) :
    ∀ i, (G.neighborSet i).ncard = (H.neighborSet i).ncard := by
  intro i
  apply le_antisymm (hle _)
  by_contra! hh
  have ht := Finset.sum_lt_sum (s := univ) (f := fun j => (G.neighborSet j).ncard)
    (g := fun j => (H.neighborSet j).ncard) (fun j _ => hle j) ⟨_,mem_univ _,hh⟩
  simp only [h.1] at ht
  exact (σ.sum_comp (fun i => (H.neighborSet i).ncard)).not_lt ht

private lemma Moves.cross_card (hf : Moves G A H B f) (hi : i ∈ A)
    (he : (G.neighborSet i).ncard = (H.neighborSet (f i)).ncard) :
    (nbr G Aᶜ i).card = (nbr H Bᶜ (f i)).card := by
  have h₁ := total_neighbors G A i
  have h₂ := total_neighbors H B (f i)
  rw [hf.degree hi,he] at h₁
  omega

private lemma complete_connector (hg : G.Connected) (hh : H.Connected)
    (hd : ∀ i, (G.neighborSet i).ncard = (H.neighborSet i).ncard)
    (ha : Moves G A H A (Equiv.refl V))
    (ht : ∀ i ∉ A, (G.neighborSet i).ncard = 2) (hc : across G A Aᶜ = 2) :
    Nonempty (G ≃g H) := by
  have h₁ : (border G A Aᶜ).card = 2 := (border_size _ _ _).trans hc
  have heq (i) (hi : i ∈ A) : (nbr G Aᶜ i).card = (nbr H Aᶜ i).card :=
    ha.cross_card hi (hd _)
  have hc' : across H A Aᶜ = 2 := (sum_congr rfl heq).symm.trans hc
  have h₂ : (border H A Aᶜ).card = 2 := (border_size _ _ _).trans hc'
  obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp (show 0 < (border G A Aᶜ).card by omega)
  obtain ⟨hx,hy,he⟩ := border_mem.mp hxy
  have hy' : 0 < (nbr G Aᶜ x).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩⟩
  rw [heq _ hx] at hy'
  obtain ⟨z,hz⟩ := card_pos.mp hy'
  obtain ⟨hz,hxz⟩ := mem_filter.mp hz
  have ht' (i) (hi : i ∉ A) : (H.neighborSet i).ncard = 2 := (hd i).symm.trans (ht _ hi)
  have p := complement_rod hg ⟨_,hx⟩ ht ((across_sym _ _ _).trans hc)
    (mem_compl.mp hy) hx he.symm
  have q := complement_rod hh ⟨_,hx⟩ ht' ((across_sym _ _ _).trans hc')
    (mem_compl.mp hz) hx hxz.symm
  obtain ⟨f,hf,hfy,hfix⟩ := p.root_iso q
  have hf₁ (i) (hi : i ∈ A) : f i = i := hfix _ (fun h => mem_compl.mp h hi)
  have heq' (j) (hj : j ∈ Aᶜ) : (nbr G A j).card = (nbr H A (f j)).card := by
    have he' := hf.cross_card hj ((ht _ (mem_compl.mp hj)).trans
      (ht' _ (mem_compl.mp ((hf.mem _).mp hj))).symm)
    rwa [compl_compl] at he'
  have cross (i) (hi : i ∈ A) (j) (hj : j ∈ Aᶜ) :
      G.Adj i j ↔ H.Adj (f i) (f j) := by
    have hj' : f j = z ↔ j = y := by rw [← hfy,f.injective.eq_iff]
    rw [hf₁ _ hi,cross_iff h₁ hx hy he hi hj,
      cross_iff h₂ hx hz hxz hi ((hf.mem _).mp hj),heq _ hi,heq' _ hj,hj']
  refine ⟨⟨f,?_⟩⟩
  intro i j
  symm
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · rw [hf₁ _ hi,hf₁ _ hj]
      exact ha.adj _ hi _ hj
    exact cross i hi j (mem_compl.mpr hj)
  by_cases hj : j ∈ A
  · rw [G.adj_comm,H.adj_comm]
    exact cross j hj i (mem_compl.mpr hi)
  exact hf.adj _ (mem_compl.mpr hi) _ (mem_compl.mpr hj)

end

/-! ## Identifying the endpoints by the degrees of leaf supports -/

section

variable {a b : V} {p q : V → V} {r s : V → T}

private def Visible (G : SimpleGraph V) (A : Finset V) (i : V) :=
  (nbr G Aᶜ i).card = 1 ∧ 2 ≤ (nbr G A i).card ∧
    (∃ v ∈ A, G.Adj v i ∧ (G.neighborSet v).ncard = 1) ∧ ¬ NearLeaf G (nbr G A i).card

private lemma MatchDeck.preserve_low (h : MatchDeck G H σ)
    (ha : Moves G A H A (Equiv.refl V))
    (ht : ∀ i ∉ A, 2 ≤ (H.neighborSet i).ncard)
    (hv : ∀ i ∈ A, 0 < (nbr G Aᶜ i).card → Visible G A i) :
    ∀ i, (G.neighborSet i).ncard ≤ 1 → (H.neighborSet i).ncard ≤ 1 := by
  let L := univ.filter fun i => (G.neighborSet i).ncard ≤ 1
  let R := univ.filter fun i => (H.neighborSet i).ncard ≤ 1
  have h₁ : L.card = R.card := Finset.card_equiv σ (fun i => by simp [L,R,h.1])
  have h₂ : R ⊆ L := by
    intro i hi
    have h₃ : (H.neighborSet i).ncard ≤ 1 := (mem_filter.mp hi).2
    have hi' : i ∈ A := by
      by_contra hh
      have := ht _ hh
      omega
    have h₄ : (nbr G A i).card ≤ 1 := by
      have he : (nbr G A i).card = (nbr H A i).card := ha.degree hi'
      rw [he]
      have := total_neighbors H A i
      omega
    have h₅ := total_neighbors G A i
    by_cases hh : 0 < (nbr G Aᶜ i).card
    · have := (hv _ hi' hh).2.1
      omega
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have heq := Finset.eq_of_subset_of_card_le h₂ h₁.le
  intro i hi
  have hi' : i ∈ R := heq.symm ▸ (mem_filter.mpr ⟨mem_univ _,hi⟩ : i ∈ L)
  exact (mem_filter.mp hi').2

private lemma MatchDeck.force_visible (h : MatchDeck G H σ)
    (ha : Moves G A H A (Equiv.refl V))
    (ht : ∀ i ∉ A, 2 ≤ (H.neighborSet i).ncard)
    (hv : ∀ i ∈ A, 0 < (nbr G Aᶜ i).card → Visible G A i)
    (hi : i ∈ A) : (G.neighborSet i).ncard ≤ (H.neighborSet i).ncard := by
  have he : (nbr G A i).card = (nbr H A i).card := ha.degree hi
  have h₁ := total_neighbors G A i
  have h₂ := total_neighbors H A i
  by_cases he' : 0 < (nbr G Aᶜ i).card
  swap
  · omega
  obtain ⟨hc,_,⟨v,hw,hw',hw''⟩,hn⟩ := hv _ hi he'
  have h₃ := h.preserve_low ha ht hv v hw''.le
  have hw₁ : H.Adj v i := (ha.adj _ hw _ hi).mp hw'
  have h₄ : 0 < (H.neighborSet v).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hw₁⟩
  by_contra! hle
  exact hn (h.symm.near ⟨v,i,hw₁,by omega,by omega⟩)

private lemma MatchDeck.connector (h : MatchDeck G H σ)
    (hg : G.Connected) (hh : H.Connected) (hc : Crown G univ C p r)
    (hk : Crown H univ D q s) (he : C.card = D.card)
    (hs : Aᶜ ⊆ C) (ht : ∀ i ∉ A, (G.neighborSet i).ncard = 2)
    (ha : across G A Aᶜ = 2)
    (hv : ∀ i ∈ A, 0 < (nbr G Aᶜ i).card → Visible G A i) :
    Nonempty (G ≃g H) := by
  have hA : A ≠ univ := by
    intro hz
    simp [hz,across,nbr] at ha
  have hB : A ∪ C = univ := eq_univ_of_forall (fun i => by
    by_cases hi : i ∈ A
    · exact mem_union_left _ hi
    exact mem_union_right _ (hs (mem_compl.mpr hi)))
  obtain ⟨f,hf,hr⟩ := h.retain_copy hc hk he hA hB
  let K := H.comap f
  let e : K ≃g H := ⟨f,fun {_ _} => Iff.rfl⟩
  have hon : Moves G A K A (Equiv.refl V) := ⟨fun _ => Iff.rfl,hf⟩
  have hk₁ (i) (hi : i ∉ A) : 2 ≤ (K.neighborSet i).ncard := by
    have hd : f i ∈ D := mem_pull.mp ((mem_union.mp
      (show i ∈ A ∪ pull f D by rw [hr]; simp)).resolve_left hi)
    have ht := hk.core_deg hd
    rw [nbr_all] at ht
    exact ht.trans (PartialTwoTree.theory_card_ncard_iso e i).le
  have hd := h.relabel f
  have heq := hd.eq_deg_of_le (by
    intro i
    by_cases hi : i ∈ A
    · exact hd.force_visible hon hk₁ hv hi
    rw [ht _ hi]
    exact hk₁ _ hi)
  obtain ⟨g⟩ := complete_connector hg (e.connected_iff.mpr hh) heq hon ht ha
  exact ⟨g.trans e⟩

private lemma Crown.parent_degree (g : Crown G univ C p r) (hi : i ∈ C)
    (hj : (G.neighborSet j).ncard = 1) (ha : G.Adj j i) :
    3 ≤ (G.neighborSet i).ncard := by
  have hsmall : j ∉ C := by
    intro hh
    have := g.core_deg hh
    rw [nbr_all,hj] at this
    omega
  have hlt : nbr G C i ⊂ nbr G univ i := ⟨nbr_le _ _ (subset_univ _),
    fun hh => hsmall (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ _,ha.symm⟩))).1⟩
  have h := card_lt_card hlt
  rw [nbr_all] at h
  have := g.thick _ hi
  omega

private lemma MatchDeck.no_connector (h : MatchDeck G H σ)
    (hg : G.Connected) (hh : H.Connected) (hc : Crown G univ C p r)
    (hk : Crown H univ D q s) (he : C.card = D.card)
    (hno : ¬ Nonempty (G ≃g H)) :
    ∀ B ⊆ C, (∀ i ∈ B, (G.neighborSet i).ncard = 2) →
      (∑ i ∈ Bᶜ, (B.filter (G.Adj i)).card) = 2 →
      ∃ i ∈ Bᶜ, 0 < (B.filter (G.Adj i)).card ∧
        ((B.filter (G.Adj i)).card ≠ 1 ∨ (∀ j, G.Adj j i → (G.neighborSet j).ncard ≠ 1) ∨
          ∃ a b, G.Adj a b ∧ (G.neighborSet a).ncard = 1 ∧
            (G.neighborSet b).ncard + 1 = (G.neighborSet i).ncard) := by
  intro B hs ht ht'
  by_contra! hn
  apply hno
  apply h.connector (A := Bᶜ) hg hh hc hk he (by rwa [compl_compl])
    (fun i hi => ht i (by simpa using hi)) (by rwa [compl_compl])
  intro i hi hd
  rw [compl_compl] at hd
  obtain ⟨h₁,⟨j,hj,hj'⟩,h₂⟩ := hn _ hi hd
  have heq := total_neighbors G Bᶜ i
  rw [compl_compl] at heq
  change (nbr G B i).card = 1 at h₁
  rw [h₁] at heq
  have hjc : j ∈ Bᶜ := mem_compl.mpr fun h => by have := ht _ h; omega
  have h₃ : 3 ≤ (G.neighborSet i).ncard := by
    obtain ⟨w,hw⟩ := card_pos.mp hd
    obtain ⟨hw,ha⟩ := mem_filter.mp hw
    have ht₁ : nbr G C w = nbr G univ w := eq_of_subset_of_card_le (nbr_le _ _ (subset_univ _))
      (by rw [nbr_all,ht _ hw]; exact hc.thick _ (hs hw))
    have hi₁ : i ∈ nbr G C w := by rw [ht₁]; exact mem_filter.mpr ⟨mem_univ _,ha.symm⟩
    exact hc.parent_degree (mem_filter.mp hi₁).1 hj' hj
  unfold Visible
  rw [compl_compl]
  refine ⟨h₁,by omega,⟨j,hjc,hj,hj'⟩,?_⟩
  rintro ⟨a,b,ha,hb,he⟩
  exact h₂ _ _ ha hb (by omega)

end

/-! ## Taking the pointwise majority of three maps of the core -/

section

variable {p q : V → V} {r s : V → T} {a b c : V ≃ V}

/- The majority of three isomorphisms, when defined everywhere, is again
an isomorphism. Every pair of vertices has a common witness. -/
omit [Fintype V] in
private lemma Moves.vote (ha : Moves G C H D a) (hb : Moves G C H D b)
    (hc : Moves G C H D c)
    (hv : ∀ i ∈ C, a i = b i ∨ a i = c i ∨ b i = c i) :
    ∃ t : V ≃ V, Moves G C H D t ∧ ∀ i ∈ C,
      (t i = a i ∧ t i = b i) ∨ (t i = a i ∧ t i = c i) ∨ (t i = b i ∧ t i = c i) := by
  let m := fun i => if a i = b i then a i else c i
  have hm (i) (hi : i ∈ C) :
      (m i = a i ∧ m i = b i) ∨ (m i = a i ∧ m i = c i) ∨ (m i = b i ∧ m i = c i) := by
    dsimp [m]
    split
    · exact .inl ⟨rfl,by assumption⟩
    next h =>
      rcases (hv i hi).resolve_left h with hh|hh
      · exact .inr (.inl ⟨hh.symm,rfl⟩)
      exact .inr (.inr ⟨hh.symm,rfl⟩)
  have pair (i) (hi : i ∈ C) (j) (hj : j ∈ C) :
      ∃ f, Moves G C H D f ∧ m i = f i ∧ m j = f j := by
    rcases hm i hi with ⟨h₁,h₂⟩|⟨h₁,h₃⟩|⟨h₂,h₃⟩ <;>
      rcases hm j hj with ⟨k₁,k₂⟩|⟨k₁,k₃⟩|⟨k₂,k₃⟩ <;>
      first | exact ⟨_,ha,h₁,k₁⟩ | exact ⟨_,hb,h₂,k₂⟩ | exact ⟨_,hc,h₃,k₃⟩
  obtain ⟨t,ht⟩ := restrict_perm (A := C) m (by
    intro i hi j hj hij
    obtain ⟨f,_,h₁,h₂⟩ := pair i hi j hj
    exact f.injective (h₁.symm.trans (hij.trans h₂)))
  have h : C.image t = D := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨f,hf,he,_⟩ := pair i hi i hi
      rw [ht _ hi,he]
      exact (hf.mem _).mp hi
    rw [card_image_of_injective _ t.injective,← ha.image,card_image_of_injective _ a.injective]
  refine ⟨t,⟨?_,?_⟩,fun i hi => by rw [ht _ hi]; exact hm _ hi⟩
  · intro i
    rw [← h]
    simp
  intro i hi j hj
  obtain ⟨f,hf,he,he'⟩ := pair i hi j hj
  rw [ht _ hi,ht _ hj,he,he']
  exact hf.adj _ hi _ hj

private def PairsOnly (G : SimpleGraph V) (C : Finset V) :=
  ∀ i ∈ C, ∀ f g, Moves G C G C f → Moves G C G C g →
    f i = i ∨ g i = i ∨ f i = g i

omit [Fintype V] in
private lemma PairsOnly.majority (hs : PairsOnly G C) (ha : Moves G C H D a)
    (hb : Moves G C H D b) (hc : Moves G C H D c) (hi : i ∈ C) :
    a i = b i ∨ a i = c i ∨ b i = c i := by
  have h := hs i hi _ _ (hb.thenMove ha.inverse) (hc.thenMove ha.inverse)
  simp only [Equiv.trans_apply,a.symm.injective.eq_iff,Equiv.symm_apply_eq] at h
  exact h.imp Eq.symm (fun hh => hh.imp Eq.symm id)

private def Miss (G : SimpleGraph V) (C : Finset V) (r : V → T)
    (H : SimpleGraph V) (D : Finset V) (s : V → T) (x : V) (a : V ≃ V) :=
  Moves G C H D a ∧ ∀ i ∈ occupied C r, i ≠ x → r i = s (a i)

omit [Fintype V] in
private lemma Trade.miss (h : Trade G C r H D s x y a) (hy : r y = tip) :
    Miss G C r H D s x a := by
  refine ⟨h.1,fun i hi hix => ?_⟩
  exact (h.2.2.2.2.2.2 _ (occ_sub hi) hix
    (fun e => (occ_mem.mp hi).2 (e.symm ▸ hy))).symm

omit [Fintype V] in
private lemma PairsOnly.align (hs : PairsOnly G C) (ha : Miss G C r H D s x a)
    (hb : Miss G C r H D s y b) (hc : Miss G C r H D s z c)
    (hx : x ≠ y) (hy : x ≠ z) (hz : y ≠ z) (he : labels C r = labels D s) :
    Align G C r H D s := by
  obtain ⟨t,ht,ht'⟩ := ha.1.vote hb.1 hc.1 (fun _ => hs.majority ha.1 hb.1 hc.1)
  apply Request.align (f := t) _ he
  refine ⟨ht,?_⟩
  intro i hi
  have hh (j k : V) (f g : V ≃ V) (hf : Miss G C r H D s j f)
      (hg : Miss G C r H D s k g) (hne : j ≠ k) (h₁ : t i = f i) (h₂ : t i = g i) :
      r i = s (t i) := by
    by_cases e : i = j
    · rw [h₂]
      exact hg.2 _ hi (e.symm ▸ hne)
    rw [h₁]
    exact hf.2 _ hi e
  rcases ht' _ (occ_sub hi) with h|h|h
  · exact hh _ _ _ _ ha hb hx h.1 h.2
  · exact hh _ _ _ _ ha hc hy h.1 h.2
  exact hh _ _ _ _ hb hc hz h.1 h.2

end

/-! ## The obstruction when every core orbit has at most two sites -/

section

variable {p q : V → V} {r s : V → T}

private lemma MatchDeck.limited (h : MatchDeck G H σ) (g : Crown G univ C p r)
    (k : Crown H univ D q s) (he : labels C r = labels D s)
    (ex : Exchange G C r H D s) (hm : Many C r) (hn : Many D s)
    (hno : ¬ Align G C r H D s) (hs : PairsOnly G C) :
    Fintype.card V = C.card + 2 := by
  obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := id hm
  have hx₁ := occ_mem.mpr ⟨hx,hx'⟩
  have hy₁ := occ_mem.mpr ⟨hy,hy'⟩
  obtain ⟨_,_,tx,tx'⟩ := h.single g k he hno hx₁
  obtain ⟨_,_,ty,ty'⟩ := h.single g k he hno hy₁
  have hocc : occupied C r = {x,y} := by
    ext z
    rw [mem_insert,mem_singleton]
    refine ⟨fun hz => ?_,by rintro (rfl | rfl) <;> assumption⟩
    by_contra! hz'
    obtain ⟨_,_,tz,tz'⟩ := h.single g k he hno hz
    exact hno (hs.align (tx.miss tx') (ty.miss ty') (tz.miss tz')
      hxy hz'.1.symm hz'.2.symm he)
  have hone (z) (hz : z ∈ occupied C r) : mass (r z) = 2 := by
    obtain ⟨w,_,⟨b,hb,hbw⟩,hw⟩ := ex.chain (h.lowers g k) (h.symm.lowers k g)
      hm hn (occ_sub hz) (n := 2) (by decide) (mass_gt (occ_mem.mp hz).2)
    obtain ⟨t,_,ht,ht'⟩ := h.single g k he hno hz
    obtain ⟨a,ha,hat⟩ := ht.site ht' (occ_mem.mp hz).2 (h.lowers g k)
      (h.symm.lowers k g) hm hn
    have h₀ := hs _ (occ_sub hz) _ _ ha hb
    rw [hat,hbw] at h₀
    rcases h₀ with h₁|h₂|h₃
    · exact ((occ_mem.mp hz).2 (h₁ ▸ ht')).elim
    · exact h₂ ▸ hw
    rw [← h₃,ht',mass_tip] at hw
    contradiction
  have hsum : ∑ i ∈ C, mass (r i) = Fintype.card V := by
    have he' := Finset.sum_fiberwise_of_maps_to g.proj (fun _ => (1 : ℕ))
    rw [← sum_congr (s₁ := C) rfl (fun i hi => (g.fits _ hi).card)]
    simpa [cell] using he'
  have h₁ := sum_sdiff (f := fun i => mass (r i)) (occ_sub (C := C) (r := r))
  have h₂ := card_sdiff_add_card_eq_card (occ_sub (C := C) (r := r))
  have h₃ (i) (hi : i ∈ C \ occupied C r) : mass (r i) = 1 := by
    obtain ⟨hi,hh⟩ := mem_sdiff.mp hi
    have he' : r i = tip := Classical.byContradiction fun he' => hh (occ_mem.mpr ⟨hi,he'⟩)
    rw [he',mass_tip]
  rw [sum_congr rfl h₃,sum_congr rfl hone,sum_const,smul_eq_mul,mul_one,sum_const,
    smul_eq_mul,hsum] at h₁
  have h₄ : (occupied C r).card = 2 := by simp [hocc,hxy]
  omega

private lemma MatchDeck.orbits (h : MatchDeck G H σ) (g : Crown G univ C p r)
    (k : Crown H univ D q s) (he : labels C r = labels D s)
    (ex : Exchange G C r H D s) (hm : Many C r) (hn : Many D s)
    (hno : ¬ Align G C r H D s) :
    let Γ := univ.filter fun f : V ≃ V => (∀ i, i ∈ C ↔ f i ∈ C) ∧
       ∀ i ∈ C, ∀ j ∈ C, G.Adj i j ↔ G.Adj (f i) (f j)
    Fintype.card V = C.card + 2 ∨
       ∃ i ∈ C, ∃ f ∈ Γ, ∃ e ∈ Γ, f i ≠ i ∧ e i ≠ i ∧ f i ≠ e i := by
  intro Γ
  by_cases hs : PairsOnly G C
  · exact .inl (h.limited g k he ex hm hn hno hs)
  unfold PairsOnly at hs
  push Not at hs
  obtain ⟨i,hi,f,e,hf,he',hh⟩ := hs
  exact .inr ⟨i,hi,f,mem_filter.mpr ⟨mem_univ _,hf.mem,hf.adj⟩,
    e,mem_filter.mpr ⟨mem_univ _,he'.mem,he'.adj⟩,hh⟩

end

section

/-- At least three vertices outside the 2-core suffice when the
automorphism group of the core has no orbit of size greater than two. -/
theorem small_orbit_reconstruction (hn : 5 ≤ Fintype.card V) (hg : G.Connected)
    (hd : SameDeck G H) (hc : ∀ i ∈ C, 2 ≤ (C.filter (G.Adj i)).card)
    (hmax : ∀ B : Finset V, (∀ i ∈ B, 2 ≤ (B.filter (G.Adj i)).card) → B ⊆ C)
    (hsize : C.card + 3 ≤ Fintype.card V)
    (hs : let Γ := univ.filter fun f : V ≃ V => (∀ i, i ∈ C ↔ f i ∈ C) ∧
       ∀ i ∈ C, ∀ j ∈ C, G.Adj i j ↔ G.Adj (f i) (f j)
     ∀ i ∈ C, ∀ f ∈ Γ, ∀ e ∈ Γ, f i = i ∨ e i = i ∨ f i = e i) : Nonempty (G ≃g H) := by
  obtain ⟨σ₀,hσ₀⟩ := id hd
  have hh : H.Connected := conn_of_conn (by omega) σ₀.symm
    (fun i => by
      obtain ⟨e⟩ := hσ₀ (σ₀.symm i)
      rw [σ₀.apply_symm_apply] at e
      exact ⟨e.symm⟩) hg
  by_contra hno
  have hl : ∃ v, (G.neighborSet v).ncard = 1 := by
    by_contra! h
    have h₁ : Thick G univ := by
      intro i _
      rw [nbr_all]
      by_cases he : (G.neighborSet i).ncard = 0
      · exfalso
        apply hno
        refine PartialTwoTree.theory_degree_forced_iso G H σ₀ hσ₀
          (deg_eq (by omega) σ₀ hσ₀) ⟨i,?_⟩
        intro j hj
        have ht := (Set.ncard_pos (Set.toFinite (G.neighborSet i))).mpr ⟨j,hj⟩
        omega
      have := h i
      omega
    have h₂ := card_le_card (hmax _ h₁)
    rw [card_univ] at h₂
    omega
  obtain ⟨A,D,p,q,r,s,g,k,he,ex,_,_,h'⟩ := residual hn hd hg hh hl hno
  have hAC : A = C := Finset.Subset.antisymm (hmax _ g.thick) (g.maximal hc (subset_univ _))
  subst A
  obtain ⟨_,hd'⟩ := match_deck (by omega) hd
  rcases h' with ⟨x,_,hx,_,ht,_⟩|⟨hm,hm'⟩
  · obtain ⟨u,hCu,_⟩ := g.single_core hx ht
    have h₁ := card_erase_add_one (mem_univ u)
    rw [← hCu,card_univ] at h₁
    omega
  rcases hd'.orbits g k he ex hm hm' (fun ha => hno (ha.iso g k)) with
    h|⟨i,hi,f,hf,e,he',h₁,h₂,h₃⟩
  · omega
  exact h₃ (((hs i hi f hf e he').resolve_left h₁).resolve_left h₂)

end

/-! ## Pinning the support when the probe creates new leaves next to it -/

section

/- A full star at the support detects the support even when the probe
creates new leaves next to it. -/
private structure Fan (G : SimpleGraph V) (A : Finset V) (x : V) : Prop where
  mem : x ∈ A
  full : ∀ i, G.Adj x i → i ∈ A
  high : ∀ i ∈ A, ¬ G.Adj x i → 2 ≤ (nbr G A i).card

private lemma CopyPart.star (ha : Fan G A x) (hf : CopyPart G A H f) (hfx : f x = x)
    (he : (G.neighborSet x).ncard = (H.neighborSet x).ncard) (i : V) :
    G.Adj x i ↔ H.Adj x (f i) := by
  have h₁ (i) (hi : G.Adj x i) : H.Adj x (f i) := by
    conv => lhs; rw [← hfx]
    exact (hf x ha.mem i (ha.full _ hi)).mp hi
  have h₂ : (nbr G univ x).image f ⊆ nbr H univ x := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,h₁ _ (mem_filter.mp hj).2⟩
  have h₃ := eq_of_subset_of_card_le h₂ (by
    rw [card_image_of_injective _ f.injective,nbr_all,nbr_all,he])
  refine ⟨h₁ i,fun h => ?_⟩
  have h₄ : f i ∈ nbr H univ x := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [← h₃] at h₄
  obtain ⟨j,hj,hj'⟩ := mem_image.mp h₄
  exact f.injective hj' ▸ (mem_filter.mp hj).2

private lemma CopyPart.detect_support (ha : Fan G A x) (hf : CopyPart G A H f)
    (he : (G.neighborSet x).ncard = (H.neighborSet x).ncard) (hu : LeafAt H u x) :
    f x = x ↔ ¬ Omit A u f := by
  constructor
  · intro h hn
    exact hn (f.symm u) (ha.full _ ((hf.star ha h he _).mpr
      (by rw [f.apply_symm_apply]; exact hu.edge.symm))) (f.apply_symm_apply _)
  intro ho
  unfold Omit at ho
  push Not at ho
  obtain ⟨j,hj,ej⟩ := ho
  by_cases hj' : G.Adj x j
  · exact (hu _).mp (ej ▸ (hf _ ha.mem _ hj).mp hj' |>.symm)
  have hle : (nbr G A j).image f ⊆ nbr H univ u := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨hk,ha'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_univ _,ej ▸ (hf _ hj _ hk).mp ha'⟩
  have hc := card_le_card hle
  rw [card_image_of_injective _ f.injective,nbr_all,hu.deg] at hc
  have := ha.high _ hj hj'
  omega

private lemma split_point {P : (V ≃ V) → Prop} (hs : ∀ f, P f → (f x = x ↔ ¬ Omit A u f)) :
    tally P = tally (pointed P x x) + tally (fun f => P f ∧ Omit A u f) := by
  unfold tally
  rw [← sum_add_distrib]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases hp : P f
  · by_cases ho : Omit A u f <;> simp [pointed,hp,hs _ hp,ho]
  simp [pointed,hp]

private lemma Aligned.star_tally (h : Aligned G H σ U u x) (hs : A ≠ univ)
    {P Q : (V ≃ V) → Prop} (hp : ∀ f g, Concord G H A f g → (P f ↔ Q g))
    (ha : ∀ f, P f → (f x = x ↔ ¬ Omit A u f))
    (hb : ∀ f, Q f → (f x = x ↔ ¬ Omit A u f)) :
    tally (pointed P x x) = tally (pointed Q x x) := by
  have he := h.deck.raw hs hp
  rw [split_point ha,split_point hb,h.deck.avoiding A u hp,h.at_u] at he
  exact Nat.add_right_cancel he

private lemma Aligned.disc (h : Aligned G H σ U u x) :
    (G.neighborSet x).ncard = (H.neighborSet x).ncard := by rw [h.deck.1,h.at_x]

private lemma Aligned.single_fan (h : Aligned G H σ U u x) (ha : Fan G A x) (hs : A ≠ univ) :
    tally (pointed (CopyPart G A G) x x) = tally (pointed (CopyPart G A H) x x) :=
  h.star_tally hs (fun _ _ => copy_iff _)
    (fun _ hf => hf.detect_support ha rfl h.leaf)
    (fun _ hf => hf.detect_support ha h.disc h.leaf')

private lemma see_fans (ha : Fan G A x) (hb : Fan G B x) (he : g x = x)
    (hk : (G.neighborSet x).ncard = (H.neighborSet x).ncard) (hu : LeafAt H u x)
    (hf : see_both G A B H g f) :
    f x = x ↔ ¬ Omit (A ∪ B.image g) u f := by
  have ha' := hf.1.detect_support ha hk hu
  have hb' := hf.2.detect_support hb hk hu
  rw [Equiv.trans_apply,he] at hb'
  constructor
  · exact fun h hn => ha'.mp h (fun i hi => hn i (mem_union_left _ hi))
  contrapose!
  intro h
  have h₁ := not_not.mp (mt ha'.mpr h)
  have h₂ := not_not.mp (mt hb'.mpr h)
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact h₁ _ hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  exact h₂ _ hk

private lemma Aligned.both_fans (h : Aligned G H σ U u x) (ha : Fan G A x) (hb : Fan G B x)
    (hs : A ∪ B.image g ≠ univ) :
    tally (Duo G A B x G x g) = tally (Duo G A B x H x g) := by
  by_cases he : g x = x
  swap
  · rw [duo_zero he,duo_zero he]
  rw [see_both_eq he,see_both_eq he]
  refine h.star_tally hs ?_ (fun _ => see_fans ha hb he rfl h.leaf)
    (fun _ => see_fans ha hb he h.disc h.leaf')
  intro f t hc
  have h₁ : Concord G H A f t := hc.sub Finset.subset_union_left
  have h₂ : Concord G H B (g.trans f) (g.trans t) := fun i hi j hj =>
    hc _ (mem_union_right _ (mem_image_of_mem _ hi)) _ (mem_union_right _ (mem_image_of_mem _ hj))
  exact and_congr (copy_iff G h₁) (copy_iff G h₂)

private lemma Aligned.fans (h : Aligned G H σ U u x) (ha : Fan G A x) (hb : Fan G B x)
    (ha' : A ≠ univ) (hb' : B ≠ univ) (hab : A ∪ B = univ) :
    ∃ e f : V ≃ V, A ∪ B.image e = univ ∧ Duo G A B x H x e f := by
  let F := fun e => tally (Duo G A B x G x e)
  let L := fun e => tally (Duo G A B x H x e)
  have eq : ∑ e, F e = ∑ e, L e := by
    unfold F L Duo
    rw [convolution,convolution,h.single_fan ha ha',h.single_fan hb hb']
  by_contra! hn
  have zero (e : V ≃ V) (he : A ∪ B.image e = univ) : L e = 0 :=
    Finset.sum_eq_zero (fun f _ => if_neg (hn e f he))
  apply eq.symm.not_lt
  apply Finset.sum_lt_sum
  · intro e _
    by_cases he : A ∪ B.image e = univ
    · rw [zero e he]; exact Nat.zero_le _
    exact (h.both_fans ha hb he).ge
  refine ⟨Equiv.refl V,mem_univ _,?_⟩
  rw [zero _ (by simpa using hab)]
  exact duo_id _ _ _ _

end

/-! ## Fixing the leaf inside the closed neighborhood -/

section

private def shell (G : SimpleGraph V) (x : V) := insert x (nbr G univ x)

private lemma shell_mem : i ∈ shell G x ↔ i = x ∨ G.Adj x i := by simp [shell,nbr]
private lemma shell_center (G : SimpleGraph V) (x : V) : x ∈ shell G x := mem_insert_self _ _

private lemma LeafAt.shell (h : LeafAt G u x) : u ∈ LeafRec.shell G x :=
  shell_mem.mpr (.inr h.edge.symm)

omit [Fintype V] in
private lemma Piece.inverse (ha : Piece G A C) : Piece G (C \ A) C :=
  ⟨sdiff_subset,fun _ hi _ hj he => mem_sdiff.mpr
    ⟨hj,fun h => (mem_sdiff.mp hi).2 (ha.2 _ h _ (mem_sdiff.mp hi).1 he.symm)⟩⟩

private lemma Piece.adj_shell (hp : Piece G A (shell G x)ᶜ) (hi : i ∈ A) (he : G.Adj i j) :
    j ∈ shell G x ∪ A := by
  by_cases hj : j ∈ shell G x
  · exact mem_union_left _ hj
  exact mem_union_right _ (hp.2 _ hi _ (mem_compl.mpr hj) he)

private lemma Aligned.shell_fan (h : Aligned G H σ U u x) (hp : Piece G A (shell G x)ᶜ) :
    Fan G (shell G x ∪ A) x := by
  refine ⟨mem_union_left _ (shell_center _ _),
    fun i hi => mem_union_left _ (shell_mem.mpr (.inr hi)),?_⟩
  intro i hi hxi
  have hi' : i ≠ u := fun e => hxi (e.symm ▸ h.leaf.edge.symm)
  have hl : nbr G univ i ⊆ nbr G (shell G x ∪ A) i := by
    intro j hj
    obtain ⟨_,ha⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨?_,ha⟩
    rcases mem_union.mp hi with hi|hi
    · exact mem_union_left _ (shell_mem.mpr (.inr
        (((shell_mem.mp hi).resolve_right hxi) ▸ ha)))
    exact hp.adj_shell hi ha
  exact (h.thick _ hi').trans ((nbr_all _ _).ge.trans (card_le_card hl))

private def Poles (G H : SimpleGraph V) (u x : V) (f : V ≃ V) :=
  Moves G (shell G x) H (shell H x) f ∧ f u = u ∧ f x = x

private lemma CopyPart.shell_map (ha : Fan G A x) (hf : CopyPart G A H f) (hfx : f x = x)
    (he : (G.neighborSet x).ncard = (H.neighborSet x).ncard) :
    Moves G (shell G x) H (shell H x) f := by
  have hs : shell G x ⊆ A := fun i hi =>
    (shell_mem.mp hi).elim (fun e => e.symm ▸ ha.mem) (ha.full _)
  refine ⟨?_,fun _ hi _ hj => hf _ (hs hi) _ (hs hj)⟩
  intro i
  have heq : f i = x ↔ i = x := by
    conv => lhs; rhs; rw [← hfx]
    exact f.injective.eq_iff
  rw [shell_mem,shell_mem,heq,hf.star ha hfx he]

omit [Fintype V] in
private lemma twin_right (ha : u ∈ A) (hb : y ∈ A) (h : ∀ i ∈ A, G.Adj u i ↔ G.Adj y i) :
    Moves G A G A (Equiv.swap u y) := by
  have hm (i) : i ∈ A ↔ Equiv.swap u y i ∈ A := by
    by_cases hi : i = u
    · simp [hi,ha,hb]
    by_cases hi' : i = y
    · simp [hi',ha,hb]
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  have ht (i) (j) (hj : j ∈ A) : G.Adj i j ↔ G.Adj (Equiv.swap u y i) j := by
    by_cases hi : i = u
    · rw [hi,Equiv.swap_apply_left,h _ hj]
    by_cases hi' : i = y
    · rw [hi',Equiv.swap_apply_right,h _ hj]
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  refine ⟨hm,?_⟩
  intro i hi j hj
  exact (ht i j hj).trans ((G.adj_comm _ _).trans
    ((ht j _ ((hm _).mp hi)).trans (G.adj_comm _ _)))

private lemma Aligned.fix_end (h : Aligned G H σ U u x) (hp : Piece G A (shell G x)ᶜ)
    (hf : CopyPart G (shell G x ∪ A) H f) (hfx : f x = x) :
    ∃ g, Poles G H u x g ∧ CopyPart G (shell G x ∪ A) H g ∧ ∀ i ∈ A, g i = f i := by
  let y := f.symm u
  have hy : f y = u := f.apply_symm_apply _
  have hm := hf.shell_map (h.shell_fan hp) hfx h.disc
  have hy' : y ∈ shell G x := (hm.mem _).mpr (hy.symm ▸ h.leaf'.shell)
  have hat : y ∈ shell G x ∪ A := mem_union_left _ hy'
  have h₁ (i) (hi : i ∈ shell G x ∪ A) : G.Adj u i ↔ G.Adj y i := by
    rw [h.leaf i,hf _ hat _ hi,hy,h.leaf' (f i)]
    conv => rhs; rhs; rw [← hfx]
    exact f.injective.eq_iff.symm
  have ht := twin_right (mem_union_left _ h.leaf.shell) hat h₁
  let g := (Equiv.swap u y).trans f
  have hu : g u = u := by simp only [g,Equiv.trans_apply,Equiv.swap_apply_left,hy]
  have hx : g x = x := by
    have hxy : x ≠ y := fun he => h.leaf.ne (hy.symm.trans ((congrArg f he.symm).trans hfx))
    rw [show g x = f (Equiv.swap u y x) from rfl,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h.leaf.ne) hxy,hfx]
  have hg : CopyPart G (shell G x ∪ A) H g := fun _ hi _ hj =>
    (ht.adj _ hi _ hj).trans (hf _ ((ht.mem _).mp hi) _ ((ht.mem _).mp hj))
  refine ⟨g,⟨hg.shell_map (h.shell_fan hp) hx h.disc,hu,hx⟩,hg,?_⟩
  intro i hi
  have hn := mem_compl.mp (hp.1 hi)
  exact congrArg f (Equiv.swap_apply_of_ne_of_ne
    (fun he => hn (he.symm ▸ h.leaf.shell)) (fun he => hn (he.symm ▸ hy')))

end

/-! ## Controlling edges outside the closed neighborhood -/

section

private lemma sum_at_degree (G : SimpleGraph V) (i : V) (d : ℕ) :
    (∑ j ∈ (nbr G univ i).filter (fun j => (G.neighborSet j).ncard = d),
      (G.neighborSet j).ncard) =
    ((nbr G univ i).filter (fun j => (G.neighborSet j).ncard = d)).card * d := by
  rw [sum_congr rfl (fun _ hj => (mem_filter.mp hj).2 : ∀ j ∈
    (nbr G univ i).filter (fun j => (G.neighborSet j).ncard = d),
      (G.neighborSet j).ncard = d),sum_const,smul_eq_mul]

private lemma Aligned.sum_shell (h : Aligned G H σ U u x) :
    ∑ i ∈ shell G x, (G.neighborSet i).ncard = ∑ i ∈ shell H x, (H.neighborSet i).ncard := by
  let L := (univ.image fun i => (G.neighborSet i).ncard) ∪
    (univ.image fun i => (H.neighborSet i).ncard)
  have h₁ : ∀ i ∈ nbr G univ x, (G.neighborSet i).ncard ∈ L := fun _ _ =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have h₂ : ∀ i ∈ nbr H univ x, (H.neighborSet i).ncard ∈ L := fun _ _ =>
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  rw [shell,shell,sum_insert (by simp [nbr]),sum_insert (by simp [nbr]),h.disc]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to h₁,← Finset.sum_fiberwise_of_maps_to h₂]
  apply Finset.sum_congr rfl
  intro d _
  rw [sum_at_degree,sum_at_degree]
  cases d with
  | zero => simp
  | succ d =>
    change ringCount G x d * _ = ringCount H x d * _
    rw [h.deck.ringCount,h.at_x]

private lemma Aligned.sum_outside (h : Aligned G H σ U u x)
    (ht : ∀ i, i ∈ shell G x ↔ f i ∈ shell H x) :
    ∑ i ∈ (shell G x)ᶜ, (G.neighborSet i).ncard =
    ∑ i ∈ (shell G x)ᶜ, (H.neighborSet (f i)).ncard := by
  have he : ∑ i, (G.neighborSet i).ncard = ∑ i, (H.neighborSet (f i)).ncard := by
    simp only [h.deck.1]
    exact (σ.sum_comp (fun i => (H.neighborSet i).ncard)).trans
      (f.sum_comp (fun i => (H.neighborSet i).ncard)).symm
  have hs : ∑ i ∈ shell G x, (G.neighborSet i).ncard =
      ∑ i ∈ shell G x, (H.neighborSet (f i)).ncard :=
    h.sum_shell.trans (Finset.sum_equiv f ht (fun _ _ => rfl)).symm
  have hsum := (sum_add_sum_compl (shell G x) (fun i => (G.neighborSet i).ncard)).trans he
  rw [← sum_add_sum_compl (shell G x) (fun i => (H.neighborSet (f i)).ncard),hs] at hsum
  exact Nat.add_left_cancel hsum

private structure Frame (G H : SimpleGraph V) (u x : V) (A : Finset V)
    (t f g : V ≃ V) : Prop where
  left : Poles G H u x f
  right : Poles G H u x g
  mem : ∀ i, i ∈ shell G x ↔ t i ∈ shell H x
  onLeft : ∀ i ∈ A, t i = f i
  onRight : ∀ i ∈ (shell G x)ᶜ \ A, t i = g i
  mapLeft : CopyPart G (shell G x ∪ A) H f
  mapRight : CopyPart G (shell G x ∪ ((shell G x)ᶜ \ A)) H g

variable {t : V ≃ V}

private lemma Frame.fit_left (h : Frame G H u x A t f g) (ha : Piece G A (shell G x)ᶜ)
    (hi : i ∈ A) (hj : G.Adj i j) : H.Adj (t i) (f j) := by
  rw [h.onLeft _ hi]
  exact (h.mapLeft _ (mem_union_right _ hi) _ (ha.adj_shell hi hj)).mp hj

private lemma Frame.fit_right (h : Frame G H u x A t f g) (ha : Piece G A (shell G x)ᶜ)
    (hi : i ∈ (shell G x)ᶜ \ A) (hj : G.Adj i j) : H.Adj (t i) (g j) := by
  rw [h.onRight _ hi]
  exact (h.mapRight _ (mem_union_right _ hi) _ (ha.inverse.adj_shell hi hj)).mp hj

private lemma neighbor_bound (f : V ≃ V) (hi : ∀ j, G.Adj i j → H.Adj y (f j))
    : (G.neighborSet i).ncard ≤ (H.neighborSet y).ncard := by
  have h : f '' G.neighborSet i ⊆ H.neighborSet y := by
    rintro _ ⟨v,hv,rfl⟩
    exact hi v hv
  rw [← Set.ncard_image_of_injective (G.neighborSet i) f.injective]
  exact Set.ncard_le_ncard h (Set.toFinite _)

private lemma Frame.out_degrees (h : Frame G H u x A t f g) (ha : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) (hi : i ∈ (shell G x)ᶜ) :
    (G.neighborSet i).ncard = (H.neighborSet (t i)).ncard := by
  have hl (i) (hi : i ∈ (shell G x)ᶜ) :
      (G.neighborSet i).ncard ≤ (H.neighborSet (t i)).ncard := by
    by_cases hi' : i ∈ A
    · exact neighbor_bound f (fun _ => h.fit_left ha hi')
    exact neighbor_bound g (fun _ => h.fit_right ha (mem_sdiff.mpr ⟨hi,hi'⟩))
  exact le_antisymm (hl _ hi) (le_of_not_gt fun hn =>
    (hd.sum_outside h.mem).not_lt (sum_lt_sum hl ⟨i,hi,hn⟩))

private lemma full_move (f : V ≃ V) (hi : ∀ j, G.Adj i j → H.Adj y (f j))
    (hc : (G.neighborSet i).ncard = (H.neighborSet y).ncard) :
    G.Adj i j ↔ H.Adj y (f j) := by
  have h : f '' G.neighborSet i ⊆ H.neighborSet y := by
    rintro _ ⟨v,hv,rfl⟩
    exact hi v hv
  have he : f '' G.neighborSet i = H.neighborSet y :=
    Set.eq_of_subset_of_ncard_le h (by rw [Set.ncard_image_of_injective _ f.injective,hc])
  refine ⟨hi _,fun h' => ?_⟩
  obtain ⟨w,hw,hwj⟩ := he.symm ▸ (show f j ∈ H.neighborSet y from h')
  exact f.injective hwj ▸ (show G.Adj i w from hw)

private lemma Frame.moves (h : Frame G H u x A t f g) (ha : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) :
    Moves G (shell G x)ᶜ H (shell H x)ᶜ t := by
  refine ⟨fun _ => by rw [mem_compl,mem_compl,h.mem],?_⟩
  have forward (i) (hi : i ∈ (shell G x)ᶜ) (j) (hj : j ∈ (shell G x)ᶜ)
      (he : G.Adj i j) : H.Adj (t i) (t j) := by
    by_cases hi' : i ∈ A
    · rw [h.onLeft _ (ha.2 _ hi' _ hj he)]
      exact h.fit_left ha hi' he
    have hi' := mem_sdiff.mpr ⟨hi,hi'⟩
    rw [h.onRight _ (ha.inverse.2 _ hi' _ hj he)]
    exact h.fit_right ha hi' he
  intro i hi j hj
  refine ⟨forward i hi j hj,fun he => ?_⟩
  have hc := h.out_degrees ha hd hi
  by_cases hi' : i ∈ A
  · have ht := full_move f (fun _ => h.fit_left ha hi') hc (j := f.symm (t j))
    rw [f.apply_symm_apply] at ht
    have ha' := ht.mpr he
    have hf : f.symm (t j) ∈ (shell G x)ᶜ := mem_compl.mpr fun hh =>
      (mem_compl.mp hj) ((h.mem _).mpr (by simpa using (h.left.1.mem _).mp hh))
    have heq := h.onLeft _ (ha.2 _ hi' _ hf ha')
    rw [f.apply_symm_apply] at heq
    exact t.injective heq ▸ ha'
  have hi' := mem_sdiff.mpr ⟨hi,hi'⟩
  have ht := full_move g (fun _ => h.fit_right ha hi') hc (j := g.symm (t j))
  rw [g.apply_symm_apply] at ht
  have ha' := ht.mpr he
  have hg : g.symm (t j) ∈ (shell G x)ᶜ := mem_compl.mpr fun hh =>
    (mem_compl.mp hj) ((h.mem _).mpr (by simpa using (h.right.1.mem _).mp hh))
  have heq := h.onRight _ (ha.inverse.2 _ hi' _ hg ha')
  rw [g.apply_symm_apply] at heq
  exact t.injective heq ▸ ha'

end

/-! ## Two independent maps of the boundary -/

section

private lemma Aligned.frame (h : Aligned G H σ U u x) (hp : Piece G A (shell G x)ᶜ)
    (ha : A.Nonempty) (hb : ((shell G x)ᶜ \ A).Nonempty) :
    ∃ t f g, Frame G H u x A t f g := by
  let W := shell G x
  let B := Wᶜ \ A
  let L := W ∪ A
  let R := W ∪ B
  have hl := h.shell_fan hp
  have hr := h.shell_fan hp.inverse
  have h₁ : L ≠ univ := by
    obtain ⟨i,hi⟩ := hb
    obtain ⟨hi',hni⟩ := mem_sdiff.mp hi
    exact fun he => (mem_union.mp (show i ∈ L by rw [he]; simp)).elim (mem_compl.mp hi') hni
  have h₂ : R ≠ univ := by
    obtain ⟨i,hi⟩ := ha
    exact fun he => (mem_union.mp (show i ∈ R by rw [he]; simp)).elim
      (mem_compl.mp (hp.1 hi)) (fun hh => (mem_sdiff.mp hh).2 hi)
  have heq : L ∪ R = univ := by
    apply eq_univ_of_forall
    intro i
    simp only [L,R,B,mem_union,mem_sdiff,mem_compl]
    tauto
  obtain ⟨e,f,hc,⟨⟨hf,hfx⟩,hg,hgx⟩⟩ := h.fans hl hr h₁ h₂ heq
  let g := e.trans f
  have hL := hf.shell_map hl hfx h.disc
  have hR := hg.shell_map hr hgx h.disc
  have hn := over_complement hc (by
    intro i hi hi'
    have hiW : i ∈ W := by
      rcases mem_union.mp hi with hi|hi
      · exact hi
      exact (mem_union.mp hi').resolve_right fun hh => (mem_sdiff.mp hh).2 hi
    exact mem_union_left _ ((hL.mem _).mpr ((hR.mem _).mp hiW)))
  have hinj := paste_injective (A := L) (f := f) (g := g)
    (fun i hi j hj he => hn j hj ((f.injective he) ▸ hi))
  let t := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have ht (i) (hi : i ∈ L) : t i = f i := if_pos hi
  have ht' (i) (hi : i ∉ L) : t i = g i := if_neg hi
  obtain ⟨a,ha₁,ha₂,ha₃⟩ := h.fix_end hp hf hfx
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := h.fix_end hp.inverse hg hgx
  refine ⟨t,a,b,ha₁,hb₁,?_,?_,?_,ha₂,hb₂⟩
  · intro i
    by_cases hi : i ∈ L
    · rw [ht _ hi,hL.mem]
    rw [ht' _ hi,hR.mem]
  · exact fun i hi => (ht _ (mem_union_right _ hi)).trans (ha₃ _ hi).symm
  intro i hi
  exact (ht' _ (fun hh => (mem_union.mp hh).elim (mem_compl.mp (mem_sdiff.mp hi).1)
    (mem_sdiff.mp hi).2)).trans (hb₃ _ hi).symm

variable {a b t e : V ≃ V}

private structure SectionMove (G H : SimpleGraph V) (u x : V) (A B : Finset V)
    (t f : V ≃ V) : Prop where
  ends : Poles G H u x f
  moved : Moves G A H B t
  contact : ∀ i ∈ A, ∀ j ∈ shell G x, G.Adj i j ↔ H.Adj (t i) (f j)

private lemma Poles.inverse (h : Poles G H u x f) : Poles H G u x f.symm :=
  ⟨h.1.inverse,f.symm_apply_eq.mpr h.2.1.symm,f.symm_apply_eq.mpr h.2.2.symm⟩

variable {K : SimpleGraph V}

private lemma Poles.compose (h : Poles G H u x f) (hk : Poles H K u x g) :
    Poles G K u x (f.trans g) :=
  ⟨h.1.thenMove hk.1,by simp only [Equiv.trans_apply,h.2.1,hk.2.1],
    by simp only [Equiv.trans_apply,h.2.2,hk.2.2]⟩

private lemma SectionMove.inverse (h : SectionMove G H u x A B t f) :
    SectionMove H G u x B A t.symm f.symm := by
  refine ⟨h.ends.inverse,h.moved.inverse,?_⟩
  intro _ hi _ hj
  simpa using (h.contact _ ((h.moved.inverse.mem _).mp hi)
    _ ((h.ends.1.inverse.mem _).mp hj)).symm

private lemma SectionMove.compose (h : SectionMove G H u x A B t f)
    (h' : SectionMove H K u x B C e g) : SectionMove G K u x A C (t.trans e) (f.trans g) :=
  ⟨h.ends.compose h'.ends,h.moved.thenMove h'.moved,
    fun _ hi _ hj => (h.contact _ hi _ hj).trans
      (h'.contact _ ((h.moved.mem _).mp hi) _ ((h.ends.1.mem _).mp hj))⟩

omit [Fintype V] in
private lemma Moves.part (h : Moves G A H B f) (hc : C ⊆ A) : Moves G C H (C.image f) f := by
  refine ⟨fun i => by simp,fun i hi j hj => h.adj _ (hc hi) _ (hc hj)⟩

omit [Fintype V] in
private lemma Moves.linked_part (h : Moves G A H B f) (hl : Linked G A) : Linked H B := by
  intro P i hi hp hs j hj
  obtain ⟨i',rfl⟩ := f.surjective i
  obtain ⟨j',rfl⟩ := f.surjective j
  exact hl (fun v => P (f v)) i' ((h.mem _).mpr hi) hp
    (fun _ hu _ hv ha => hs _ ((h.mem _).mp hu) _ ((h.mem _).mp hv) ((h.adj _ hu _ hv).mp ha))
    j' ((h.mem _).mpr hj)

omit [Fintype V] in
private lemma Moves.move_piece (h : Moves G A H B f) (hp : Piece G C A) :
    Piece H (C.image f) B := by
  constructor
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact (h.mem _).mp (hp.1 hk)
  intro i hi j hj ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨l,rfl⟩ := f.surjective j
  have hl := (h.mem _).mpr hj
  exact mem_image_of_mem _ (hp.2 _ hk _ hl ((h.adj _ (hp.1 hk) _ hl).mpr ha))

private lemma Frame.section_left (h : Frame G H u x A t f g) (ha : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) :
    SectionMove G H u x A (A.image t) t f := by
  refine ⟨h.left,(h.moves ha hd).part ha.1,?_⟩
  intro i hi j hj
  rw [h.onLeft _ hi]
  exact h.mapLeft _ (mem_union_right _ hi) _ (mem_union_left _ hj)

private lemma Frame.section_other (h : Frame G H u x A t f g) (ha : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) (hb : Piece G B (shell G x)ᶜ) (hdj : Disjoint B A) :
    SectionMove G H u x B (B.image t) t g := by
  refine ⟨h.right,(h.moves ha hd).part hb.1,?_⟩
  intro i hi j hj
  have hi' := mem_sdiff.mpr ⟨hb.1 hi,disjoint_left.mp hdj hi⟩
  rw [h.onRight _ hi']
  exact h.mapRight _ (mem_union_right _ hi') _ (mem_union_left _ hj)

end

/-! ## Patching the two orientations at a support of degree three -/

section

variable {a b t e : V ≃ V}

private def Flexible (G : SimpleGraph V) (A : Finset V) (u x : V) :=
  ∀ f, Poles G G u x f → ∃ t, SectionMove G G u x A A t f

private lemma SectionMove.modify (hs : SectionMove G H u x A B t f)
    (hg : Poles G H u x g) (he : ∀ i ∈ shell G x, f i = g i) :
    SectionMove G H u x A B t g :=
  ⟨hg,hs.moved,fun _ hi _ hj => by rw [← he _ hj]; exact hs.contact _ hi _ hj⟩

private lemma SectionMove.neutral (hp : Poles G G u x f) (he : ∀ i ∈ shell G x, f i = i) :
    SectionMove G G u x A A (Equiv.refl _) f :=
  ⟨hp,reflexive _ _,fun _ _ _ hj => by rw [he _ hj]; rfl⟩

private lemma Frame.patch (h : Frame G H u x A t f g) (ha : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x)
    (hs : SectionMove G G u x A A e (g.trans f.symm)) :
    Nonempty (G ≃g H) := by
  let B := (shell G x)ᶜ \ A
  let R := shell G x ∪ B
  have hu (i) : i ∈ R ↔ i ∉ A := by
    simp only [R,B,mem_union,mem_sdiff,mem_compl]
    exact ⟨fun hh => hh.elim (fun h hi => mem_compl.mp (ha.1 hi) h) And.right,
      fun hn => (em (i ∈ shell G x)).imp id (fun hi => ⟨hi,hn⟩)⟩
  have hv (i) : i ∉ R ↔ i ∈ A := by simp only [hu,not_not]
  have h₁ := hs.compose (h.section_left ha hd)
  refine hd.deck.paste (A := R) (g := e.trans t) h.mapRight
    (fun i hi j hj => (h₁.moved.adj _ ((hv _).mp hi) _ ((hv _).mp hj)).mp) ?_ ?_
  · intro i hi j hj he
    have hj' := (hs.moved.mem _).mp ((hv _).mp hj)
    change g i = t (e j) at he
    rcases mem_union.mp hi with hi|hi
    · exact mem_compl.mp (ha.1 hj') ((h.mem _).mpr (he ▸ (h.right.1.mem _).mp hi))
    rw [← h.onRight _ hi] at he
    exact (mem_sdiff.mp hi).2 (t.injective he ▸ hj')
  intro i hi j hj hij
  have hj' := (hv _).mp hj
  rcases mem_union.mp hi with hi|hi
  · have he := (h₁.contact j hj' i hi).mp hij.symm
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using he.symm
  exact ((mem_sdiff.mp hi).2 (ha.2 _ hj' _ (mem_sdiff.mp hi).1 hij.symm)).elim

private lemma Frame.differ (h : Frame G H u x A t f g) (ha : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) (hn : ¬ Nonempty (G ≃g H)) :
    ∃ i ∈ shell G x, f i ≠ g i := by
  by_contra! he
  exact hn (h.patch ha hd (SectionMove.neutral (h.right.compose h.left.inverse)
    (fun _ hi => by rw [Equiv.trans_apply,← he _ hi,Equiv.symm_apply_apply])))

private lemma Aligned.no_flex (h : Aligned G H σ U u x) (hp : Piece G A (shell G x)ᶜ)
    (ha : A.Nonempty) (hb : ((shell G x)ᶜ \ A).Nonempty)
    (hn : ¬ Nonempty (G ≃g H)) : ¬ Flexible G A u x := by
  intro he
  obtain ⟨_,_,_,hf⟩ := h.frame hp ha hb
  obtain ⟨_,hs⟩ := he _ (hf.right.compose hf.left.inverse)
  exact hn (hf.patch hp h hs)

private def pins (G : SimpleGraph V) (u x : V) := (nbr G univ x).erase u

private lemma pins_mem : i ∈ pins G u x ↔ i ≠ u ∧ G.Adj x i := by simp [pins,nbr]

private lemma LeafAt.pins_card (h : LeafAt G u x) (hd : (G.neighborSet x).ncard = 3) :
    (pins G u x).card = 2 := by
  have he : u ∈ nbr G univ x := mem_filter.mpr ⟨mem_univ _,h.edge.symm⟩
  rw [pins,card_erase_of_mem he,nbr_all,hd]

private lemma Poles.pin (h : Poles G H u x f) (hi : i ∈ pins G u x) : f i ∈ pins H u x := by
  obtain ⟨hi,ha⟩ := pins_mem.mp hi
  have hi' := (h.1.mem _).mp (shell_mem.mpr (.inr ha))
  exact pins_mem.mpr ⟨by rw [← h.2.1]; exact f.injective.ne hi,
    (shell_mem.mp hi').resolve_left (by rw [← h.2.2]; exact f.injective.ne ha.ne')⟩

private lemma Poles.one_pin (h : Poles G H u x f) (k : Poles G H u x g) (hu : LeafAt H u x)
    (hd : (H.neighborSet x).ncard = 3) (hi : i ∈ pins G u x) (he : f i = g i) :
    ∀ j ∈ shell G x, f j = g j := by
  intro j hj
  rcases shell_mem.mp hj with rfl|hj
  · exact h.2.2.trans k.2.2.symm
  by_cases hu' : j = u
  · rw [hu',h.2.1,k.2.1]
  by_cases hj' : j = i
  · rwa [hj']
  have hj₁ := pins_mem.mpr ⟨hu',hj⟩
  have hz : ((pins H u x).erase (f i)).card ≤ 1 := by
    rw [card_erase_of_mem (h.pin hi),hu.pins_card hd]
  apply card_le_one_iff.mp hz
  · exact mem_erase.mpr ⟨f.injective.ne hj',h.pin hj₁⟩
  exact mem_erase.mpr ⟨by rw [he]; exact g.injective.ne hj',k.pin hj₁⟩

private lemma Poles.binary (h : Poles G H u x f) (k : Poles G H u x g) (l : Poles G H u x e)
    (hu : LeafAt G u x) (hv : LeafAt H u x)
    (hd : (G.neighborSet x).ncard = 3) (hd' : (H.neighborSet x).ncard = 3) :
    (∀ i ∈ shell G x, f i = g i) ∨ (∀ i ∈ shell G x, f i = e i) ∨
      (∀ i ∈ shell G x, g i = e i) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (pins G u x).card by rw [hu.pins_card hd]; decide)
  by_cases hh : f i = g i
  · exact .inl (h.one_pin k hv hd' hi hh)
  by_cases hh' : f i = e i
  · exact .inr (.inl (h.one_pin l hv hd' hi hh'))
  have hz : ((pins H u x).erase (f i)).card ≤ 1 := by
    rw [card_erase_of_mem (h.pin hi),hv.pins_card hd']
  exact .inr (.inr (k.one_pin l hv hd' hi (card_le_one_iff.mp hz
    (mem_erase.mpr ⟨Ne.symm hh,k.pin hi⟩) (mem_erase.mpr ⟨Ne.symm hh',l.pin hi⟩))))

private lemma Flexible.of_switch (hs : SectionMove G G u x A A t f)
    (hu : LeafAt G u x) (hd : (G.neighborSet x).ncard = 3)
    (hn : ∃ i ∈ shell G x, f i ≠ i) : Flexible G A u x := by
  intro g hg
  have hid : Poles G G u x (Equiv.refl V) := ⟨reflexive _ _,rfl,rfl⟩
  rcases hg.binary hs.ends hid hu hu hd hd with h|h|h
  · exact ⟨t,hs.modify hg (fun _ hi => (h _ hi).symm)⟩
  · exact ⟨_,SectionMove.neutral hg h⟩
  obtain ⟨i,hi,hh⟩ := hn
  exact (hh (h i hi)).elim

end

/-! ## Using two opposite copies of one component -/

section

variable {a b t e : V ≃ V}

omit [Fintype V] in
private lemma Piece.union_piece (ha : Piece G A C) (hb : Piece G B C) : Piece G (A ∪ B) C :=
  ⟨union_subset ha.1 hb.1,fun _ hi _ hj h => (mem_union.mp hi).elim
    (fun hi => mem_union_left _ (ha.2 _ hi _ hj h)) (fun hi => mem_union_right _ (hb.2 _ hi _ hj h))⟩

omit [Fintype V] in
private lemma Piece.no_cross (ha : Piece G A C) (hb : Piece G B C) (hd : Disjoint A B)
    (hi : i ∈ A) (hj : j ∈ B) : ¬ G.Adj i j :=
  fun h => disjoint_right.mp hd hj (ha.2 _ hi _ (hb.1 hj) h)

omit [Fintype V] in
private lemma Piece.aligned (ha : Piece G A C) (hb : Piece G B C) (hla : Linked G A)
    (hlb : Linked G B) : A = B ∨ Disjoint A B := by
  by_cases hd : Disjoint A B
  · exact .inr hd
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hd
  exact .inl (Finset.Subset.antisymm (hla.within hb ha.1 hi hi') (hlb.within ha hb.1 hi' hi))

private lemma Poles.reciprocal (hf : Poles G G u x f) (hu : LeafAt G u x)
    (hd : (G.neighborSet x).ncard = 3) : ∀ i ∈ shell G x, f.symm i = f i := by
  have hid : Poles G G u x (Equiv.refl V) := ⟨reflexive _ _,rfl,rfl⟩
  rcases hf.inverse.binary hf hid hu hu hd hd with h|h|h
  · exact h
  · intro i hi
    have he : f.symm i = i := h i hi
    exact he.trans (f.symm_apply_eq.mp he)
  intro i hi
  have he : f i = i := h i hi
  rw [he]
  exact f.symm_apply_eq.mpr he.symm

private lemma SectionMove.exchange (hs : SectionMove G G u x A B t f)
    (hu : LeafAt G u x) (hd : (G.neighborSet x).ncard = 3)
    (ha : Piece G A C) (hb : Piece G B C) (hdj : Disjoint A B) :
    ∃ e, SectionMove G G u x (A ∪ B) (A ∪ B) e f := by
  let m := fun i => if i ∈ A then t i else t.symm i
  have ma (i) (hi : i ∈ A) : m i = t i := if_pos hi
  have mb (i) (hi : i ∈ B) : m i = t.symm i := if_neg (disjoint_right.mp hdj hi)
  have ha' (i) (hi : i ∈ A) : m i ∈ B := (ma _ hi).symm ▸ (hs.moved.mem _).mp hi
  have hb' (i) (hi : i ∈ B) : m i ∈ A := (mb _ hi).symm ▸ (hs.moved.inverse.mem _).mp hi
  have hm (i) (hi : i ∈ A ∪ B) : m (m i) = i := by
    rcases mem_union.mp hi with hi|hi
    · rw [mb _ (ha' _ hi),ma _ hi,t.symm_apply_apply]
    rw [ma _ (hb' _ hi),mb _ hi,t.apply_symm_apply]
  obtain ⟨e,he⟩ := restrict_perm (A := A ∪ B) m
    (fun i hi j hj hij => by rw [← hm i hi,hij,hm j hj])
  have he₁ : (A ∪ B).image e = A ∪ B := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [he _ hj]
      exact (mem_union.mp hj).elim (fun h => mem_union_right _ (ha' _ h))
        (fun h => mem_union_left _ (hb' _ h))
    rw [card_image_of_injective _ e.injective]
  refine ⟨e,hs.ends,⟨mem_stable he₁,?_⟩,?_⟩
  · intro i hi j hj
    rw [he _ hi,he _ hj]
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [ma _ hi,ma _ hj]
      exact hs.moved.adj _ hi _ hj
    · exact iff_of_false (ha.no_cross hb hdj hi hj) (hb.no_cross ha hdj.symm (ha' _ hi) (hb' _ hj))
    · exact iff_of_false (hb.no_cross ha hdj.symm hi hj) (ha.no_cross hb hdj (hb' _ hi) (ha' _ hj))
    rw [mb _ hi,mb _ hj]
    exact hs.moved.inverse.adj _ hi _ hj
  intro i hi j hj
  rw [he _ hi]
  rcases mem_union.mp hi with hi|hi
  · rw [ma _ hi]
    exact hs.contact _ hi _ hj
  rw [mb _ hi,← hs.ends.reciprocal hu hd _ hj]
  exact hs.inverse.contact _ hi _ hj

private lemma Flexible.pair (hs : SectionMove G G u x A B t f)
    (hu : LeafAt G u x) (hd : (G.neighborSet x).ncard = 3)
    (ha : Piece G A C) (hb : Piece G B C) (hla : Linked G A) (hlb : Linked G B)
    (hn : ∃ i ∈ shell G x, f i ≠ i) : Flexible G (A ∪ B) u x := by
  rcases ha.aligned hb hla hlb with h|h
  · subst B
    rw [union_idempotent]
    exact Flexible.of_switch hs hu hd hn
  obtain ⟨_,he⟩ := hs.exchange hu hd ha hb h
  exact Flexible.of_switch he hu hd hn

end

/-! ## Excluding three components after removal of the closed neighborhood -/

section

private def PairCover (G : SimpleGraph V) (C : Finset V) :=
  ∃ A B, A ∪ B = C ∧ Linked G A ∧ Linked G B

omit [Fintype V] in
private lemma PairCover.transfer (h : PairCover G C) (hf : Moves G C H D f) : PairCover H D := by
  obtain ⟨A,B,hc,ha,hb⟩ := h
  subst C
  exact ⟨_,_,by rw [← image_union,hf.image],(hf.part subset_union_left).linked_part ha,
    (hf.part subset_union_right).linked_part hb⟩

omit [Fintype V] in
private lemma two_components (h : ¬ PairCover G C) :
    ∃ A B D, Piece G A C ∧ Piece G B C ∧ Piece G D C ∧
      Linked G A ∧ Linked G B ∧ Linked G D ∧
      A.Nonempty ∧ B.Nonempty ∧ D.Nonempty ∧ Disjoint A B ∧ Disjoint A D ∧ Disjoint B D := by
  have he : Linked G ∅ := fun _ _ hi => (notMem_empty _ hi).elim
  have h₁ (A B : Finset V) (hs : A ⊆ C) (ht : B ⊆ C) (ha : Linked G A) (hb : Linked G B) :
      (C \ (A ∪ B)).Nonempty := by
    by_contra! hn
    exact h ⟨A,B,Finset.Subset.antisymm (union_subset hs ht)
      (sdiff_eq_empty_iff_subset.mp hn),ha,hb⟩
  obtain ⟨a,ha⟩ := h₁ _ _ (empty_subset _) (empty_subset _) he he
  obtain ⟨A,ha,hA,hp⟩ := component_at G (mem_sdiff.mp ha).1
  obtain ⟨b,hb⟩ := h₁ _ _ hp.1 (empty_subset _) hA he
  obtain ⟨B,hb',hB,hq⟩ := component_at G (mem_sdiff.mp hb).1
  obtain ⟨c,hc⟩ := h₁ _ _ hp.1 hq.1 hA hB
  obtain ⟨D,hc',hD,hr⟩ := component_at G (mem_sdiff.mp hc).1
  refine ⟨_,_,_,hp,hq,hr,hA,hB,hD,⟨_,ha⟩,⟨_,hb'⟩,⟨_,hc'⟩,?_,?_,?_⟩
  · exact (hp.aligned hq hA hB).resolve_left fun e =>
      (mem_sdiff.mp hb).2 (mem_union_left _ (e.symm ▸ hb'))
  · exact (hp.aligned hr hA hD).resolve_left fun e =>
      (mem_sdiff.mp hc).2 (mem_union_left _ (e.symm ▸ hc'))
  exact (hq.aligned hr hB hD).resolve_left fun e =>
    (mem_sdiff.mp hc).2 (mem_union_right _ (e.symm ▸ hc'))

variable {a b t e : V ≃ V}

private lemma Frame.separate (h : Frame G H u x A t f g) (k : Frame G H u x B e a b)
    (hd : Aligned G H σ U u x) (hn : ¬ Nonempty (G ≃g H))
    (ht : (G.neighborSet x).ncard = 3) (hp : Piece G A (shell G x)ᶜ)
    (hq : Piece G B (shell G x)ᶜ) (hl : Linked G A) (ha : A.Nonempty)
    (hdj : Disjoint A B) (hc : ¬ PairCover G (shell G x)ᶜ) :
    ¬ (∀ i ∈ shell G x, g i = b i) := by
  intro he
  have hmt := h.moves hp hd
  have hme := k.moves hq hd
  have hf := h.section_left hp hd
  have hb := k.section_other hq hd hp hdj
  have hs := hf.inverse.compose hb
  have h₁ := hmt.move_piece hp
  have h₂ := hme.move_piece hp
  have h₃ := hf.moved.linked_part hl
  have h₄ := hb.moved.linked_part hl
  have hw := h₁.union_piece h₂
  have hlt : ((shell H x)ᶜ \ (A.image t ∪ A.image e)).Nonempty := by
    by_contra! hne
    exact hc (PairCover.transfer
      ⟨_,_,Finset.Subset.antisymm hw.1 (sdiff_eq_empty_iff_subset.mp hne),h₃,h₄⟩ hmt.inverse)
  have hn' : ¬ Nonempty (H ≃g G) := fun ⟨l⟩ => hn ⟨l.symm⟩
  obtain ⟨i,hi⟩ := ha
  apply hd.flip.no_flex hw ⟨_,mem_union_left _ (mem_image_of_mem _ hi)⟩ hlt hn'
  apply Flexible.pair hs hd.leaf' (hd.disc.symm.trans ht) h₁ h₂ h₃ h₄
  obtain ⟨j,hj,hne⟩ := h.differ hp hd hn
  exact ⟨_,(hf.ends.1.mem _).mp hj,by
    rw [Equiv.trans_apply,Equiv.symm_apply_apply,← he _ hj]
    exact Ne.symm hne⟩

private lemma Aligned.at_most_two (h : Aligned G H σ U u x)
    (ht : (G.neighborSet x).ncard = 3) (hn : ¬ Nonempty (G ≃g H)) :
    PairCover G (shell G x)ᶜ := by
  by_contra hc
  obtain ⟨A,B,D,hp,hq,hr,hl,hl',_,ha,hb,hd,h₁,h₂,h₃⟩ := two_components hc
  have hh (A B : Finset V) (hp : Piece G A (shell G x)ᶜ) (hq : Piece G B (shell G x)ᶜ)
      (ha : A.Nonempty) (hb : B.Nonempty) (hj : Disjoint A B) :
      ∃ t f g, Frame G H u x A t f g := by
    obtain ⟨i,hi⟩ := hb
    exact h.frame hp ha ⟨i,mem_sdiff.mpr ⟨hq.1 hi,disjoint_right.mp hj hi⟩⟩
  obtain ⟨_,_,_,a⟩ := hh _ _ hp hq ha hb h₁
  obtain ⟨_,_,_,b⟩ := hh _ _ hq hr hb hd h₃
  obtain ⟨_,_,_,c⟩ := hh _ _ hr hp hd ha h₂.symm
  rcases a.right.binary b.right c.right h.leaf h.leaf' ht (h.disc.symm.trans ht) with he|he|he
  · exact a.separate b h hn ht hp hq hl ha h₁ hc he
  · exact a.separate c h hn ht hp hr hl ha h₂ hc he
  exact b.separate c h hn ht hq hr hl' hb h₃ hc he

end

section

omit [Fintype V] in
private lemma PairCover.card (h : PairCover G C) :
    Nat.card (G.induce (↑C : Set V)).ConnectedComponent ≤ 2 := by
  let K := G.induce (↑C : Set V)
  let _ := Fintype.ofFinite K.ConnectedComponent
  let X := fun A : Finset V => univ.filter (fun c : K.ConnectedComponent =>
      ∃ i : (↑C : Set V), i.val ∈ A ∧ K.connectedComponentMk i = c)
  have small (A : Finset V) (ha : A ⊆ C) (hl : Linked G A) : (X A).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro c d hc hd
    obtain ⟨i,hi,rfl⟩ := (mem_filter.mp hc).2
    obtain ⟨j,hj,rfl⟩ := (mem_filter.mp hd).2
    let P := fun v => ∀ hv : v ∈ C, K.connectedComponentMk i = K.connectedComponentMk ⟨v,hv⟩
    have h₁ : P i.val := fun _ => rfl
    have h₂ (a) (ha' : a ∈ A) (b) (_hb : b ∈ A) (he : G.Adj a b) (hp : P a) :
        P b := fun hb => (hp (ha ha')).trans
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := K)
            (v := ⟨a,ha ha'⟩) (w := ⟨b,hb⟩) he)
    exact hl P i.val hi h₁ h₂ _ hj j.property
  obtain ⟨A,B,he,ha,hb⟩ := h
  have hall : X A ∪ X B = univ := by
    apply eq_univ_of_forall
    intro c
    refine SimpleGraph.ConnectedComponent.ind (G := K) ?_ c
    intro i
    have hi : i.val ∈ A ∪ B := he.symm ▸ (show i.val ∈ C from i.property)
    rcases mem_union.mp hi with hi|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,i,hi,rfl⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,i,hi,rfl⟩)
  have h₁ := small A (he ▸ subset_union_left) ha
  have h₂ := small B (he ▸ subset_union_right) hb
  change Nat.card K.ConnectedComponent ≤ 2
  rw [Nat.card_eq_fintype_card,← card_univ,← hall]
  exact (card_union_le _ _).trans (by omega)

private lemma Aligned.bound_remote (h : Aligned G H σ U u x)
    (ht : (G.neighborSet x).ncard = 3) (hn : ¬ Nonempty (G ≃g H)) :
    Nat.card (G.induce {i | i ≠ x ∧ ¬ G.Adj x i}).ConnectedComponent ≤ 2 := by
  have he : {i | i ≠ x ∧ ¬ G.Adj x i} = (↑(shell G x)ᶜ : Set V) := by
    ext i
    simp [shell_mem]
  rw [he]
  exact (h.at_most_two ht hn).card

end

section

/-- A unique leaf next to a vertex of degree three is sufficient whenever
deleting the closed neighborhood of that vertex leaves at least three
components. This argument needs neither connectedness nor a minor bound. -/
theorem separated_reconstruction (hn : 5 ≤ Fintype.card V) (hd : SameDeck G H)
    (hu : (G.neighborSet u).ncard = 1) (hx : G.Adj u x)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (ht : (G.neighborSet x).ncard = 3)
    (hc : 3 ≤ Nat.card (G.induce {i | i ≠ x ∧ ¬ G.Adj x i}).ConnectedComponent) :
    Nonempty (G ≃g H) := by
  obtain ⟨_,h⟩ := match_deck (by omega) hd
  obtain ⟨z,hz⟩ := exists_parent hu
  have he := (hz x).mp hx
  subst z
  obtain ⟨_,_,⟨e⟩,ha⟩ := h.pin_support hz hmin
  by_contra hno
  have := ha.bound_remote ht (fun ⟨f⟩ => hno ⟨f.trans e⟩)
  omega

end

/-! ## Extension of automorphisms and the case of a twin of the support -/

section

private def StableOn (G : SimpleGraph V) (A : Finset V) (f : V ≃ V) :=
  (∀ i, i ∈ A ↔ f i ∈ A) ∧ ∀ i ∈ A, ∀ j ∈ A, G.Adj i j ↔ G.Adj (f i) (f j)

private lemma Aligned.blocked (h : Aligned G H σ U u x) (hp : Piece G A (shell G x)ᶜ)
    (ha : A.Nonempty) (hb : ((shell G x)ᶜ \ A).Nonempty)
    (hn : ¬ Nonempty (G ≃g H)) :
    ∃ f : V ≃ V, f u = u ∧ f x = x ∧ StableOn G (shell G x) f ∧
      ∀ g, StableOn G (shell G x ∪ A) g → ∃ i ∈ shell G x, f i ≠ g i := by
  by_contra! he
  apply h.no_flex hp ha hb hn
  intro f hf
  obtain ⟨g,hg,he'⟩ := he f hf.2.1 hf.2.2 ⟨hf.1.mem,hf.1.adj⟩
  have h₁ : (shell G x).image g = shell G x :=
    (image_congr (fun _ hi => (he' _ hi).symm)).trans hf.1.image
  have h₂ (i) : i ∈ A ↔ g i ∈ A := by
    have hs := mem_stable h₁ i
    have hh := hg.1 i
    rw [mem_union,mem_union] at hh
    by_cases hi : i ∈ shell G x
    · exact iff_of_false (fun hj => mem_compl.mp (hp.1 hj) hi)
        (fun hj => mem_compl.mp (hp.1 hj) (hs.mp hi))
    simpa only [hi,hs.not.mp hi,false_or] using hh
  refine ⟨g,hf,⟨h₂,fun _ hi _ hj => hg.2 _ (mem_union_right _ hi) _ (mem_union_right _ hj)⟩,?_⟩
  intro i hi j hj
  rw [he' _ hj]
  exact hg.2 _ (mem_union_right _ hi) _ (mem_union_left _ hj)

private lemma MatchDeck.boundary (hd : MatchDeck G H σ) (hu : LeafAt G u x)
    (ht : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard) (hn : ¬ Nonempty (G ≃g H)) :
    let W := insert x (univ.filter (G.Adj x))
    let R := fun (S : Finset V) (f : V ≃ V) => (∀ i, i ∈ S ↔ f i ∈ S) ∧
        ∀ i ∈ S, ∀ j ∈ S, G.Adj i j ↔ G.Adj (f i) (f j)
    ∀ A ⊂ Wᶜ, A.Nonempty → (∀ i ∈ A, ∀ j ∈ Wᶜ, G.Adj i j → j ∈ A) →
      ∃ f : V ≃ V, f u = u ∧ f x = x ∧ R W f ∧
        ∀ g, R (W ∪ A) g → ∃ i ∈ W, f i ≠ g i := by
  intro W R A ha ha' hc
  obtain ⟨K,_,⟨e⟩,h⟩ := hd.pin_support hu ht
  obtain ⟨i,hi,hj⟩ := not_subset.mp ha.2
  exact h.blocked ⟨ha.1,hc⟩ ha' ⟨_,mem_sdiff.mpr ⟨hi,hj⟩⟩ (fun ⟨f⟩ => hn ⟨f.trans e⟩)

private lemma Aligned.full_star (h : Aligned G H σ U u x) (ha : (shell G x)ᶜ.Nonempty) :
    ∃ f, Poles G H u x f := by
  have hp : Piece G ∅ (shell G x)ᶜ := ⟨empty_subset _,by simp⟩
  have hh := h.shell_fan hp
  have he : shell G x ∪ ∅ ≠ univ := by
    obtain ⟨v,hv⟩ := ha
    simpa only [union_empty] using (fun e : shell G x = univ =>
      mem_compl.mp hv (e.symm ▸ mem_univ _))
  have hn := h.single_fan hh he
  have hpos : 0 < tally (pointed (CopyPart G (shell G x ∪ ∅) G) x x) :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl V,mem_univ _,by
      rw [if_pos]
      · decide
      exact ⟨fun _ _ _ _ => Iff.rfl,rfl⟩⟩
  rw [hn] at hpos
  obtain ⟨_,hf,hfx⟩ := count_pos hpos
  obtain ⟨g,hg,_⟩ := h.fix_end hp hf hfx
  exact ⟨g,hg⟩

private lemma Aligned.outside_one (h : Aligned G H σ U u x) (hi : i ∈ (shell G x)ᶜ)
    (ht : ∀ v, G.Adj i v ↔ G.Adj x v ∧ v ≠ u)
    (hc : (shell G x)ᶜ ⊆ {i}) : Nonempty (G ≃g H) := by
  obtain ⟨f,hf⟩ := h.full_star ⟨_,hi⟩
  have hj : ((shell G x)ᶜ : Finset V) = {i} :=
    Finset.Subset.antisymm hc (singleton_subset_iff.mpr hi)
  have h₁ := h.sum_outside hf.1.mem
  rw [hj,sum_singleton,sum_singleton] at h₁
  have h₂ : ∀ v, H.Adj (f i) (f v) → G.Adj i v := by
    intro v hv
    rw [ht]
    have hi' : f i ≠ x := fun he => mem_compl.mp hi
      ((hf.1.mem _).mpr (he.symm ▸ shell_center _ _))
    have hv' : v ∈ shell G x := by
      by_contra hv'
      exact hv.ne' (congrArg f (mem_singleton.mp (hc (mem_compl.mpr hv'))))
    refine ⟨(shell_mem.mp hv').resolve_left ?_,?_⟩
    · intro he
      apply mem_compl.mp hi
      apply (hf.1.mem _).mpr
      apply shell_mem.mpr
      right
      rw [he,hf.2.2] at hv
      exact hv.symm
    intro he
    rw [he,hf.2.1] at hv
    exact hi' ((h.leaf' _).mp hv.symm)
  have h₃ (v) (hv : G.Adj i v) : H.Adj (f i) (f v) := by
    have e := full_move f.symm (i := f i) (y := i) (G := H) (H := G)
      (fun j => by obtain ⟨k,rfl⟩ := f.surjective j; simpa using h₂ k) h₁.symm (j := f v)
    exact e.mpr (by simpa using hv)
  apply h.deck.iso_of_edges f
  intro a b hab
  by_cases ha : a ∈ shell G x
  · by_cases hb : b ∈ shell G x
    · exact (hf.1.adj _ ha _ hb).mp hab
    have he := mem_singleton.mp (hc (mem_compl.mpr hb))
    subst b
    exact (h₃ _ hab.symm).symm
  have he := mem_singleton.mp (hc (mem_compl.mpr ha))
  subst a
  exact h₃ _ hab

private lemma Aligned.twin_neighbor (h : Aligned G H σ U u x) (hi : i ≠ x)
    (ht : ∀ v, G.Adj i v ↔ G.Adj x v ∧ v ≠ u) : Nonempty (G ≃g H) := by
  have him : i ∈ (shell G x)ᶜ :=
    mem_compl.mpr fun he => (shell_mem.mp he).elim hi
      (fun ha => ((ht x).mp ha.symm).1.ne rfl)
  have hp : Piece G {i} (shell G x)ᶜ := by
    refine ⟨singleton_subset_iff.mpr him,?_⟩
    intro j hj k hk he
    rw [mem_singleton.mp hj] at he
    exact (mem_compl.mp hk (shell_mem.mpr (.inr ((ht _).mp he).1))).elim
  by_cases ha : (shell G x)ᶜ ⊆ {i}
  · exact h.outside_one him ht ha
  obtain ⟨v,hv,hv'⟩ := not_subset.mp ha
  by_contra hn
  apply h.no_flex hp (singleton_nonempty _) ⟨v,mem_sdiff.mpr ⟨hv,hv'⟩⟩ hn
  intro f hf
  refine ⟨Equiv.refl _,hf,reflexive _ _,?_⟩
  intro j hj k hk
  rw [mem_singleton.mp hj,Equiv.refl_apply,ht,ht]
  have hx : G.Adj x k ↔ G.Adj x (f k) := by
    simpa only [hf.2.2] using hf.1.adj _ (shell_center G x) _ hk
  have hu : f k = u ↔ k = u := by
    conv => lhs; rhs; rw [← hf.2.1]
    exact f.injective.eq_iff
  rw [hx,ne_eq,ne_eq,hu]

/-- A unique leaf whose support has a false twin after removal of
the leaf determines the whole graph from the deck. -/
theorem twin_support_reconstruction (hn : 3 ≤ Fintype.card V) (hd : SameDeck G H)
    (hu : (G.neighborSet u).ncard = 1) (hx : G.Adj u x)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (hi : i ≠ x) (ht : ∀ v, G.Adj i v ↔ G.Adj x v ∧ v ≠ u) :
    Nonempty (G ≃g H) := by
  obtain ⟨_,h⟩ := match_deck hn hd
  obtain ⟨z,hz⟩ := exists_parent hu
  have he := (hz x).mp hx
  subst z
  obtain ⟨_,_,⟨e⟩,ha⟩ := h.pin_support hz hmin
  obtain ⟨f⟩ := ha.twin_neighbor hi ht
  exact ⟨f.trans e⟩

end

/-! ## Separating the common neighbors of two possible supports -/

section

variable {a b c : V}

private def common (G : SimpleGraph V) (x y : V) := univ.filter fun i => G.Adj x i ∧ G.Adj y i

private lemma common_mem : i ∈ common G x y ↔ G.Adj x i ∧ G.Adj y i := by simp [common]

private def rest (u x y : V) := univ.filter fun i => i ≠ u ∧ i ≠ x ∧ i ≠ y

private lemma rest_mem : i ∈ rest u x y ↔ i ≠ u ∧ i ≠ x ∧ i ≠ y := by simp [rest]

omit [Fintype V] in
private lemma linked_one (G : SimpleGraph V) (i : V) : Linked G {i} := by
  intro P j hj hj' _ k hk
  rwa [mem_singleton.mp hk,← mem_singleton.mp hj]

omit [Fintype V] in
private lemma linked_pair (ha : G.Adj x y) : Linked G {x,y} :=
  (linked_one G y).insert_vertex (mem_singleton_self _) ha.symm

/-- Three common neighbors of two vertices in a graph with no K4 minor
lie in different components after the two vertices are removed. -/
private lemma shared_path (hn : ¬ HasK4Minor G) (hxy : x ≠ y) (hl : Linked G A)
    (hx : x ∉ A) (hy : y ∉ A) (ha : a ∈ common G x y) (hb : b ∈ common G x y)
    (hc : c ∈ common G x y) (ha' : a ∈ A) (hb' : b ∈ A) (hc' : c ∉ A) : a = b := by
  by_contra hab
  obtain ⟨S,hs,hm⟩ := linked_minimal hl ha' hb'
  obtain ⟨hxa,hya⟩ := common_mem.mp ha
  obtain ⟨hxb,hyb⟩ := common_mem.mp hb
  obtain ⟨hxc,hyc⟩ := common_mem.mp hc
  have h₁ := (disjoint_singleton_left.mpr (show y ∉ S from fun h => hy (hs h)))
  have h₂ : Disjoint ({x,c} : Finset V) S := by
    rw [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun h => hx (hs h),fun h => hc' (hs h)⟩
  have h₃ : Disjoint ({x,c} : Finset V) {y} :=
    disjoint_singleton_right.mpr (by simp [Ne.symm hxy,hyc.ne])
  have hx' : x ∈ ({x,c} : Finset V) := mem_insert_self _ _
  have hy' : y ∈ ({y} : Finset V) := mem_singleton_self _
  apply hn
  rcases hm.split hm.2.1 hm.2.2.1 hab with ht|ht
  · exact ht.four (linked_one _ _) h₁ h₂ h₃ ⟨_,hy',hya⟩ ⟨_,hy',hyb⟩ hy'
      (linked_pair hxc) ⟨_,hx',hxa⟩ ⟨_,hx',hxb⟩ ⟨c,by simp,hyc.symm⟩
  exact ht.four (linked_one _ _) h₁ h₂ h₃ ⟨_,hy',hyb⟩ ⟨_,hy',hya⟩ hy'
    (linked_pair hxc) ⟨_,hx',hxa⟩ ⟨_,hx',hxb⟩ ⟨c,by simp,hyc.symm⟩

private lemma shared_separate (hn : ¬ HasK4Minor G) (hxy : x ≠ y) (hc : 3 ≤ (common G x y).card)
    (hl : Linked G A) (hx : x ∉ A) (hy : y ∉ A)
    (ha : a ∈ common G x y) (hb : b ∈ common G x y)
    (ha' : a ∈ A) (hb' : b ∈ A) : a = b := by
  by_contra hne
  obtain ⟨c,hc',hca,hcb⟩ : ∃ c ∈ common G x y, c ≠ a ∧ c ≠ b := by
    by_contra! h
    have hs : common G x y ⊆ {a,b} := by
      intro i hi
      by_cases hi' : i = a
      · simp [hi']
      simp [h i hi hi']
    have hh := card_le_card hs
    rw [card_pair hne] at hh
    omega
  by_cases h : c ∈ A
  swap
  · exact hne (shared_path hn hxy hl hx hy ha hb hc' ha' hb' h)
  obtain ⟨S,hs,hm⟩ := linked_minimal hl ha' hb'
  by_cases he : c ∈ S
  swap
  · exact hne (shared_path hn hxy hm.1 (mt (@hs _) hx) (mt (@hs _) hy) ha hb hc'
      hm.2.1 hm.2.2.1 he)
  obtain ⟨B,ha'',hl',hp,hb'',v,hv,hvc⟩ := hm.parts he hca
  have hs' := hp.1.trans (erase_subset _ _)
  have hsub : insert c B ⊆ A := insert_subset h (hs'.trans hs)
  exact hca (shared_path hn hxy (hl'.insert_vertex hv hvc) (mt (@hsub _) hx) (mt (@hsub _) hy)
    hc' ha hb (mem_insert_self _ _) (mem_insert_of_mem ha'') (by simp [Ne.symm hcb,hb'']))

private structure Rival (G H : SimpleGraph V) (σ : V ≃ V) (u x y : V) : Prop where
  deck : MatchDeck G H σ
  left : LeafAt G u x
  right : LeafAt H u y
  same : Agree G H univ u
  fixed : σ u = u
  distinct : x ≠ y
  low : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard
  nok : ¬ HasK4Minor G
  count : 3 ≤ (common G x y).card
  large : (G.neighborSet y).ncard + 3 ≤ 2 * (common G x y).card ∨
    G.Adj x y ∧ (G.neighborSet y).ncard + 2 ≤ 2 * (common G x y).card ∨
    ∀ z ∈ rest u x y, (G.Adj x y → G.Adj y z) →
      (common G y z).card + 1 < (common G x y).card

private lemma Rival.sub (h : Rival G H σ u x y) : common G x y ⊆ rest u x y := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := common_mem.mp hi
  exact rest_mem.mpr ⟨fun he => h.distinct ((h.left _).mp (he ▸ h₂.symm)).symm,h₁.ne',h₂.ne'⟩

private lemma Rival.separate (h : Rival G H σ u x y) (hl : Linked G A) (hs : A ⊆ rest u x y)
    (ha : a ∈ common G x y) (hb : b ∈ common G x y) (ha' : a ∈ A) (hb' : b ∈ A) : a = b :=
  shared_separate h.nok h.distinct h.count hl
    (fun hx => (rest_mem.mp (hs hx)).2.1 rfl) (fun hy => (rest_mem.mp (hs hy)).2.2 rfl)
    ha hb ha' hb'

private lemma Rival.bound (h : Rival G H σ u x y) (hz : z ∈ rest u x y)
    (hadj : G.Adj x y → G.Adj y z) :
    (common G y z).card + 1 < (common G x y).card := by
  let P := common G x y
  let Q := common G y z
  have hi : (P ∩ Q).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    have hi₁ := (common_mem.mp hi').2
    have hj₁ := (common_mem.mp hj').2
    have hl : Linked G (insert i {z,j}) :=
      (linked_pair hj₁).insert_vertex (mem_insert_self _ _) hi₁
    exact h.separate hl (insert_subset (h.sub hi) (insert_subset hz (singleton_subset_iff.mpr
      (h.sub hj)))) hi hj (mem_insert_self _ _) (by simp)
  have he := card_union_add_card_inter P Q
  have hp : P ∪ Q ⊆ nbr G univ y := by
    intro i hi'
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hi').elim
      (fun h => (common_mem.mp h).2) (fun h => (common_mem.mp h).1)⟩
  have hle := card_le_card hp
  rw [nbr_all] at hle
  change Q.card + 1 < P.card
  rcases h.large with h₁|⟨hxy,h₁⟩|h₁
  · change (G.neighborSet y).ncard + 3 ≤ 2 * P.card at h₁
    omega
  · change (G.neighborSet y).ncard + 2 ≤ 2 * P.card at h₁
    by_cases hj : z ∈ P
    · have hd : P ∩ Q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi'
        obtain ⟨hi',hi''⟩ := mem_inter.mp hi'
        have ha := (common_mem.mp hi'').2
        exact ha.ne (h.separate (linked_pair ha) (insert_subset hz
          (singleton_subset_iff.mpr (h.sub hi'))) hj hi' (by simp) (by simp))
      rw [hd,card_empty] at he
      omega
    have ht : (P ∪ Q).card < (nbr G univ y).card := by
      apply card_lt_card
      refine ⟨hp,fun hs => ?_⟩
      have hz' := hs (mem_filter.mpr ⟨mem_univ _,hadj hxy⟩)
      exact (common_mem.mp ((mem_union.mp hz').resolve_left hj)).2.ne rfl
    rw [nbr_all] at ht
    omega
  exact h₁ _ hz hadj

end

/-! ## Identifying both supports in a probe -/

section

variable {a b c : V}

private def post (G : SimpleGraph V) (u x y : V) := insert u (insert x (insert y (common G x y)))

private lemma post_mem : i ∈ post G u x y ↔ i = u ∨ i = x ∨ i = y ∨ i ∈ common G x y := by
  simp only [post,mem_insert]

private lemma far_post : i ∉ post G u x y ↔ i ∈ rest u x y ∧ i ∉ common G x y := by
  simp only [post_mem,rest_mem,not_or,ne_eq,and_assoc]

private lemma Rival.lookup (h : Rival G H σ u x y) (hi : i ∈ rest u x y) (hj : j ∈ rest u x y) :
    G.Adj i j ↔ H.Adj i j :=
  h.same i (mem_univ _) (rest_mem.mp hi).1 _ (mem_univ _) (rest_mem.mp hj).1

private lemma Rival.far (h : Rival G H σ u x y) (hi : i ∈ rest u x y) (he : G.Adj i j)
    (hj : j ∉ rest u x y) : j = x ∨ j = y := by
  by_contra! hn
  exact hj (rest_mem.mpr ⟨fun e => (rest_mem.mp hi).2.1 ((h.left _).mp
    (e ▸ he.symm)),hn⟩)

private lemma Rival.tx (h : Rival G H σ u x y)
    (hf : CopyPart G A H f) (hfu : f u = σ u)
    (hu : u ∈ A) (hx : x ∈ A) : f x = y := by
  have hh := (hf _ hu _ hx).mp h.left.edge
  rw [hfu,h.fixed] at hh
  exact (h.right _).mp hh

private lemma Rival.ty (h : Rival G H σ u x y)
    (hf : CopyPart G A H f) (hfu : f u = σ u)
    (hu : u ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (hc : (common G x y).card ≤ (common G x y ∩ A).card + 1) : f y = x := by
  have hfx := h.tx hf hfu hu hx
  rw [h.fixed] at hfu
  by_contra hn
  have hy' : f y ∈ rest u x y := rest_mem.mpr
    ⟨fun e => h.right.ne (f.injective (hfu.trans e.symm)),hn,by
      conv => rhs; rw [← hfx]
      exact f.injective.ne h.distinct.symm⟩
  have hs : (common G x y ∩ A).image f ⊆ common G y (f y) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    have hne : f i ≠ u := fun e => (rest_mem.mp (h.sub hi)).1 (f.injective (e.trans hfu.symm))
    obtain ⟨h₁,h₂⟩ := common_mem.mp hi
    have h₃ := (hf _ hx _ hi').mp h₁
    rw [hfx] at h₃
    exact common_mem.mpr
      ⟨(h.same _ (mem_univ _) (Ne.symm h.right.ne) _ (mem_univ _) hne).mpr h₃,
       (h.same _ (mem_univ _) (rest_mem.mp hy').1 _ (mem_univ _) hne).mpr
         ((hf _ hy _ hi').mp h₂)⟩
  have hle := card_le_card hs
  rw [card_image_of_injective _ f.injective] at hle
  have hh : G.Adj x y → G.Adj y (f y) := by
    intro he
    have he' := (hf _ hx _ hy).mp he
    rw [hfx] at he'
    exact (h.same _ (mem_univ _) h.right.ne.symm _ (mem_univ _) (rest_mem.mp hy').1).mpr he'
  have := h.bound hy' hh
  omega

private lemma Rival.solid (h : Rival G H σ u x y) (hu : u ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (hc : (common G x y).card ≤ (common G x y ∩ A).card + 1)
    (hs : ∀ i ∈ A, i ∉ post G u x y → ∀ j, G.Adj i j → j ∈ A) : Sound G A u := by
  refine ⟨hu,?_⟩
  intro i hi hi'
  have ht := h.count
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (common G x y ∩ A).card by omega)
  obtain ⟨ha,ha'⟩ := mem_inter.mp ha
  obtain ⟨hb,hb'⟩ := mem_inter.mp hb
  by_cases he : i ∈ post G u x y
  · rcases (post_mem.mp he).resolve_left hi' with rfl|rfl|hc'
    · exact at_least_two ha' hb' hab (common_mem.mp ha).1 (common_mem.mp hb).1
    · exact at_least_two ha' hb' hab (common_mem.mp ha).2 (common_mem.mp hb).2
    exact at_least_two hx hy h.distinct (common_mem.mp hc').1.symm (common_mem.mp hc').2.symm
  have hm : nbr G univ i ⊆ nbr G A i := by
    intro j hj
    exact mem_filter.mpr ⟨hs _ hi he _ (mem_filter.mp hj).2,(mem_filter.mp hj).2⟩
  exact (h.low _ hi').trans ((nbr_all _ _).ge.trans (card_le_card hm))

private def Transpose (G : SimpleGraph V) (u x y : V) (f : V ≃ V) :=
  f u = u ∧ f x = y ∧ f y = x ∧ ∀ i, i ∈ common G x y ↔ f i ∈ common G x y

private lemma Rival.transpose (h : Rival G H σ u x y) (hs : post G u x y ⊆ A)
    (hf : CopyPart G A H f) (hfu : f u = σ u) : Transpose G u x y f := by
  have hu := hs (post_mem.mpr (.inl rfl))
  have hx := hs (post_mem.mpr (.inr (.inl rfl)))
  have hy := hs (post_mem.mpr (.inr (.inr (.inl rfl))))
  have hsub : common G x y ⊆ A := fun _ hi => hs (post_mem.mpr (.inr (.inr (.inr hi))))
  have hfx := h.tx hf hfu hu hx
  have hfy := h.ty hf hfu hu hx hy (by rw [inter_eq_left.mpr hsub]; omega)
  rw [h.fixed] at hfu
  refine ⟨hfu,hfx,hfy,mem_stable ?_⟩
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hi' : f i ≠ u := fun e => (rest_mem.mp (h.sub hi)).1 (f.injective (e.trans hfu.symm))
    obtain ⟨h₁,h₂⟩ := common_mem.mp hi
    have h₃ := (hf _ hx _ (hsub hi)).mp h₁
    have h₄ := (hf _ hy _ (hsub hi)).mp h₂
    rw [hfx] at h₃
    rw [hfy] at h₄
    exact common_mem.mpr
      ⟨(h.same _ (mem_univ _) (Ne.symm h.left.ne) _ (mem_univ _) hi').mpr h₄,
       (h.same _ (mem_univ _) (Ne.symm h.right.ne) _ (mem_univ _) hi').mpr h₃⟩
  rw [card_image_of_injective _ f.injective]

private lemma Transpose.post (h : Transpose G u x y f) (i) :
    i ∈ LeafRec.post G u x y ↔ f i ∈ LeafRec.post G u x y := by
  rw [post_mem,post_mem,← h.2.2.2]
  have h₁ (a b) (he : f a = b) : f i = b ↔ i = a := by rw [← he,f.injective.eq_iff]
  rw [h₁ _ _ h.1,h₁ _ _ h.2.1,h₁ _ _ h.2.2.1]
  tauto

end

section

variable {a b c : V}

private lemma Rival.bare (h : Rival G H σ u x y) (hc : c ∈ common G x y)
    (hn : ∀ i ∈ rest u x y, ¬ G.Adj c i) : Nonempty (G ≃g H) := by
  let A := univ.erase c
  obtain ⟨hcu,hcx,hcy⟩ := rest_mem.mp (h.sub hc)
  have hu : u ∈ A := mem_erase.mpr ⟨hcu.symm,mem_univ _⟩
  have hx : x ∈ A := mem_erase.mpr ⟨hcx.symm,mem_univ _⟩
  have hy : y ∈ A := mem_erase.mpr ⟨hcy.symm,mem_univ _⟩
  have hh : (common G x y).card ≤ (common G x y ∩ A).card + 1 := by
    have he : common G x y ∩ A = (common G x y).erase c := by ext; simp [A,and_comm]
    rw [he,card_erase_add_one hc]
  have hs := h.solid hu hx hy hh (fun _ _ hi j he => mem_erase.mpr
    ⟨fun e => hn _ (far_post.mp hi).1 (e ▸ he.symm),mem_univ _⟩)
  obtain ⟨f,hf,hfu⟩ := h.deck.point_copy hs h.left.deg
    (fun h => (notMem_erase _ _) (h.symm ▸ mem_univ c))
  have hfx := h.tx hf hfu hu hx
  have hfy := h.ty hf hfu hu hx hy hh
  have hfc : f c ∈ common G x y := by
    by_contra hn'
    have hle : common G x y ⊆ ((common G x y).erase c).image f := by
      intro j hj
      obtain ⟨i,rfl⟩ := f.surjective j
      have hi : i ≠ c := fun e => hn' (e ▸ hj)
      have hi' := (rest_mem.mp (h.sub hj)).1
      obtain ⟨h₁,h₂⟩ := common_mem.mp hj
      have h₃ := (h.same _ (mem_univ _) (Ne.symm h.left.ne) _ (mem_univ _) hi').mp h₁
      have h₄ := (h.same _ (mem_univ _) (Ne.symm h.right.ne) _ (mem_univ _) hi').mp h₂
      rw [← hfy] at h₃
      rw [← hfx] at h₄
      have hiA := mem_erase.mpr ⟨hi,mem_univ _⟩
      exact mem_image_of_mem _ (mem_erase.mpr ⟨hi,common_mem.mpr
        ⟨(hf _ hx _ hiA).mpr h₄,(hf _ hy _ hiA).mpr h₃⟩⟩)
    have h₁ := card_le_card hle
    rw [card_image_of_injective _ f.injective] at h₁
    have := card_erase_add_one hc
    omega
  have other (i) (he : G.Adj c i) : H.Adj (f c) (f i) := by
    have hix : i ∉ rest u x y := fun hi => hn _ hi he
    have ht := (rest_mem.mp (h.sub hfc)).1
    rcases h.far (h.sub hc) he hix with rfl|rfl
    · rw [hfx]
      exact ((h.same _ (mem_univ _) h.right.ne.symm _ (mem_univ _) ht).mp
        (common_mem.mp hfc).2).symm
    rw [hfy]
    exact ((h.same _ (mem_univ _) h.left.ne.symm _ (mem_univ _) ht).mp
      (common_mem.mp hfc).1).symm
  apply h.deck.iso_of_edges f
  intro i j he
  by_cases hi : i = c
  · subst i
    exact other _ he
  by_cases hj : j = c
  · subst j
    exact (other _ he.symm).symm
  exact (hf _ (mem_erase.mpr ⟨hi,mem_univ _⟩) _ (mem_erase.mpr ⟨hj,mem_univ _⟩)).mp he

private lemma Rival.other (h : Rival G H σ u x y) (ha : a ∈ common G x y)
    (hb : b ∈ common G x y) : ¬ G.Adj a b := by
  intro he
  exact he.ne (h.separate (linked_pair he) (insert_subset (h.sub ha)
    (singleton_subset_iff.mpr (h.sub hb))) ha hb (by simp) (by simp))

private lemma Rival.active (h : Rival G H σ u x y) (hn : ¬ Nonempty (G ≃g H))
    (hc : c ∈ common G x y) : ∃ i ∉ post G u x y, G.Adj c i := by
  by_contra! hh
  apply hn (h.bare hc ?_)
  intro i hi he
  have hi' : i ∉ common G x y := fun he' => h.other hc he' he
  exact hh _ (far_post.mpr ⟨hi,hi'⟩) he

private lemma Rival.owns (h : Rival G H σ u x y)
    (hp : Piece G D (rest u x y)) (hl : Linked G D)
    (hc : c ∈ common G x y) (hc' : c ∈ D)
    (hb : b ∈ common G x y) (hi : i ∈ D) (ha : G.Adj b i) : b = c :=
  h.separate hl hp.1 hb hc (hp.2 _ hi _ (h.sub hb) ha.symm) hc'

end

/-! ## Gluing the separated groups of common neighbors -/

section

variable {a b c : V} {e : V ≃ V}

private lemma Rival.join_base (h : Rival G H σ u x y) (hn : ¬ Nonempty (G ≃g H))
    (hp : Piece G D (rest u x y)) (hl : Linked G D)
    (hc : c ∈ common G x y) (hc' : c ∈ D)
    (he : (post G u x y ∪ D) ∪ (post G u x y ∪ Dᶜ).image e = univ)
    (hf : CopyPart G (post G u x y ∪ D) H f) (ht : Transpose G u x y f)
    (hg : CopyPart G (post G u x y ∪ Dᶜ) H (e.trans f))
    (hs : Transpose G u x y (e.trans f)) : e c = c := by
  let W := post G u x y
  have hec : e c ∈ common G x y := (ht.2.2.2 _).mpr ((hs.2.2.2 _).mp hc)
  have hgc : f (e c) ∈ common G x y := (hs.2.2.2 _).mp hc
  obtain ⟨v,hv,hev⟩ := h.active hn hgc
  have hev' := (h.lookup (h.sub hgc) (far_post.mp hv).1).mp hev
  obtain ⟨i,rfl⟩ := f.surjective v
  have hi : i ∉ W := mt (ht.post i).mp hv
  by_cases hi' : i ∈ D
  · have hi'' := (hf _ (mem_union_left _ (post_mem.mpr (.inr (.inr (.inr hec)))))
      _ (mem_union_right _ hi')).mpr hev'
    exact h.owns hp hl hc hc' hec hi' hi''
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_union.mp
    (show i ∈ (W ∪ D) ∪ (W ∪ Dᶜ).image e by rw [he]; simp)).resolve_left
      (fun h => (mem_union.mp h).elim hi hi'))
  have hj' : j ∉ W := mt (hs.post j).mp hv
  have hnot := mem_compl.mp ((mem_union.mp hj).resolve_left hj')
  have hh := (hg _ (mem_union_left _ (post_mem.mpr (.inr (.inr (.inr hc))))) _ hj).mpr hev'
  exact (hnot (hp.2 _ hc' _ (far_post.mp hj').1 hh)).elim

private lemma Rival.join_tips (h : Rival G H σ u x y) (hn : ¬ Nonempty (G ≃g H))
    (hp : Piece G D (rest u x y)) (hl : Linked G D)
    (hc : c ∈ common G x y) (hc' : c ∈ D)
    (he : (post G u x y ∪ D) ∪ (post G u x y ∪ Dᶜ).image e = univ)
    (hf : CopyPart G (post G u x y ∪ D) H f) (ht : Transpose G u x y f)
    (hg : CopyPart G (post G u x y ∪ Dᶜ) H (e.trans f))
    (hs : Transpose G u x y (e.trans f)) : Nonempty (G ≃g H) := by
  let W := post G u x y
  let B := W ∪ Dᶜ
  let g := e.trans f
  have hec := h.join_base hn hp hl hc hc' he hf ht hg hs
  have heW (i) : i ∈ W ↔ e i ∈ W := (hs.post i).trans (ht.post _).symm
  have he' : D ∪ B.image e = univ := by
    apply eq_univ_of_forall
    intro i
    rcases mem_union.mp (show i ∈ (W ∪ D) ∪ B.image e by rw [he]; simp) with hi|hi
    · rcases mem_union.mp hi with hi|hi
      · exact mem_union_right _ (mem_image.mpr ⟨e.symm i,mem_union_left _
          ((heW _).mpr (by simpa)),e.apply_symm_apply _⟩)
      exact mem_union_left _ hi
    exact mem_union_right _ hi
  have hout := over_complement he' (by
    intro i hi hi'
    have h₁ := rest_mem.mp (hp.1 hi)
    have h₂ := (mem_union.mp hi').resolve_right fun hh => mem_compl.mp hh hi
    have h₃ := (((post_mem.mp h₂).resolve_left h₁.1).resolve_left h₁.2.1).resolve_left h₁.2.2
    rw [h.separate hl hp.1 h₃ hc hi hc',hec]
    exact hc')
  refine h.deck.paste (A := D) (f := f) (g := g)
    (fun _ hi _ hj => hf _ (mem_union_right _ hi) _ (mem_union_right _ hj))
    (fun _ hi _ hj => (hg _ (mem_union_right _ (mem_compl.mpr hi))
      _ (mem_union_right _ (mem_compl.mpr hj))).mp)
    (fun _ hi _ hj heq => hout _ hj ((f.injective heq) ▸ hi)) ?_
  intro i hi j hj hij
  have hj' : j ∉ rest u x y := fun h' => hj (hp.2 _ hi _ h' hij)
  rcases h.far (hp.1 hi) hij hj' with h₁|h₁
  · rw [h₁] at hij ⊢
    rw [show g x = f x from hs.2.1.trans ht.2.1.symm]
    exact (hf _ (mem_union_right _ hi) _
      (mem_union_left _ (post_mem.mpr (.inr (.inl rfl))))).mp hij
  rw [h₁] at hij ⊢
  rw [show g y = f y from hs.2.2.1.trans ht.2.2.1.symm]
  exact (hf _ (mem_union_right _ hi) _
    (mem_union_left _ (post_mem.mpr (.inr (.inr (.inl rfl)))))).mp hij

private lemma Rival.iso (h : Rival G H σ u x y) : Nonempty (G ≃g H) := by
  by_contra hn
  let W := post G u x y
  obtain ⟨c,hc,b,hb,hcb⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) h.count)
  obtain ⟨D,hc',hl,hp⟩ := component_at G (h.sub hc)
  have hb' : b ∉ D := fun hh => hcb (h.separate hl hp.1 hc hb hc' hh)
  let A := W ∪ D
  let B := W ∪ Dᶜ
  have ha : A ≠ univ := by
    obtain ⟨i,hi,he⟩ := h.active hn hb
    intro h'
    have hi' := (mem_union.mp (show i ∈ A by rw [h']; simp)).resolve_left hi
    exact hb' (hp.2 _ hi' _ (h.sub hb) he.symm)
  have hb₁ : B ≠ univ := by
    obtain ⟨i,hi,he⟩ := h.active hn hc
    intro h'
    have hi' := (mem_union.mp (show i ∈ B by rw [h']; simp)).resolve_left hi
    exact mem_compl.mp hi' (hp.2 _ hc' _ (far_post.mp hi).1 he)
  have hs (S) (ht : Piece G S (rest u x y)) : Sound G (W ∪ S) u := by
    have hsub : common G x y ⊆ W ∪ S :=
      fun _ hi => mem_union_left _ (post_mem.mpr (.inr (.inr (.inr hi))))
    apply h.solid (mem_union_left _ (post_mem.mpr (.inl rfl)))
      (mem_union_left _ (post_mem.mpr (.inr (.inl rfl))))
      (mem_union_left _ (post_mem.mpr (.inr (.inr (.inl rfl)))))
      (by rw [inter_eq_left.mpr hsub]; omega)
    intro i hi hi' j he
    by_cases hj : j ∈ W
    · exact mem_union_left _ hj
    exact mem_union_right _ (ht.2 _ ((mem_union.mp hi).resolve_left hi') _ (far_post.mp hj).1 he)
  have hB : B = W ∪ (rest u x y \ D) := by
    ext i
    simp only [B,mem_union,mem_compl,mem_sdiff]
    by_cases hi : i ∈ W
    · simp [hi]
    simp [hi,(far_post.mp hi).1]
  have h₁ : Sound G A u := hs D hp
  have h₂ : Sound G B u := hB.symm ▸ hs _ hp.inverse
  have hu : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro i
    simp only [A,B,mem_union,mem_compl]
    tauto
  obtain ⟨_,_,he,⟨⟨hf,hfu⟩,hg,hgu⟩⟩ := h.deck.span h.left.deg h₁ h₂ ha hb₁ hu
  exact hn (h.join_tips hn hp hl hc hc' he hf (h.transpose subset_union_left hf hfu)
    hg (h.transpose subset_union_left hg hgu))

end

section

private lemma MatchDeck.far_rival (hd : MatchDeck G H σ) (ha : Agree G H univ u) (hfix : σ u = u)
    (hu : LeafAt G u x) (hy : LeafAt H u y) (hne : x ≠ y) (hk : ¬ HasK4Minor G)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard) (hno : ¬ Nonempty (G ≃g H))
    (hn : 5 ≤ Fintype.card V) :
    2 * (common G x y).card < (G.neighborSet x).ncard + 2 ∧
    3 * (G.neighborSet x).ncard < 2 * Fintype.card V + 3 := by
  have hd' : (G.neighborSet y).ncard + 1 = (G.neighborSet x).ncard := by
    rw [← degree_stripped hu y,← degree_stripped hu x,if_neg (Ne.symm hne),
      if_pos rfl,parent_degree ha hu hy hd]
  have hh := hmin _ hy.ne.symm
  have h₁ : 2 * (common G x y).card < (G.neighborSet x).ncard + 2 := by
    by_contra! h
    exact hno (Rival.iso (σ := σ) (u := u) (x := x) (y := y)
      ⟨hd,hu,hy,ha,hfix,hne,hmin,hk,by omega,.inl (by omega)⟩)
  refine ⟨h₁,?_⟩
  by_contra! hbig
  have he : nbr G univ x ∩ nbr G univ y = common G x y := by
    ext i
    simp [nbr,common]
  have h₂ := card_union_add_card_inter (nbr G univ x) (nbr G univ y)
  rw [he,nbr_all,nbr_all] at h₂
  have h₃ := card_le_univ (nbr G univ x ∪ nbr G univ y)
  have hxy : G.Adj x y := by
    by_contra h
    have h₄ : nbr G univ x ∪ nbr G univ y ⊂ univ := by
      refine ⟨subset_univ _,fun hs => ?_⟩
      have ha' := hs (mem_univ x)
      rcases mem_union.mp ha' with hx|hx
      · exact (mem_filter.mp hx).2.ne rfl
      exact h (mem_filter.mp hx).2.symm
    have h₅ := card_lt_card h₄
    rw [card_univ] at h₅
    omega
  exact hno (Rival.iso (σ := σ) (u := u) (x := x) (y := y)
    ⟨hd,hu,hy,ha,hfix,hne,hmin,hk,by omega,.inr (.inl ⟨hxy,by omega⟩)⟩)

/-- A leaf on a vertex of degree at least two thirds of the order plus one
determines a graph with no K4 minor and no other vertex of degree below two. -/
theorem large_support_reconstruction (hn : 5 ≤ Fintype.card V) (hk : ¬ HasK4Minor G)
    (hd : SameDeck G H) (hu : (G.neighborSet u).ncard = 1) (hx : G.Adj u x)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (hs : 2 * Fintype.card V + 3 ≤ 3 * (G.neighborSet x).ncard) :
    Nonempty (G ≃g H) := by
  obtain ⟨_,h⟩ := match_deck (by omega) hd
  obtain ⟨z,hz⟩ := exists_parent hu
  have he := (hz x).mp hx
  subst z
  obtain ⟨K,τ,⟨e⟩,h',hτ,ha⟩ := h.normalize u
  by_contra hno
  have hne : ¬ Nonempty (G ≃g K) := fun ⟨j⟩ => hno ⟨j.trans e⟩
  obtain ⟨y,hy⟩ := exists_parent (G := K) (u := u) (by rw [← hτ,← h'.1]; exact hu)
  have hxy : x ≠ y := by
    intro hxy
    subst y
    exact hne (by rw [ha.same_leaf hz hy]; exact ⟨SimpleGraph.Iso.refl⟩)
  exact (h'.far_rival ha hτ hz hy hxy hk hmin hne hn).2.not_ge hs

/-- If moving a unique leaf preserves the deck, then either the move gives
an isomorphic graph or the second support has a competing common neighborhood. -/
theorem common_support_reconstruction {y : V} (hn : 3 ≤ Fintype.card V)
    (hk : ¬ HasK4Minor G) (hd : SameDeck G H)
    (ha : ∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ H.Adj i j)
    (hu : ∀ i, G.Adj u i ↔ i = x) (hv : ∀ i, H.Adj u i ↔ i = y)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (hc : let c := fun a b => (Finset.univ.filter fun i => G.Adj a i ∧ G.Adj b i).card
          3 ≤ c x y ∧ ∀ z, z ≠ u → z ≠ x → z ≠ y → (G.Adj x y → G.Adj y z) →
            c y z + 1 < c x y) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ,h⟩ := match_deck hn hd
  have hv' : LeafAt H u y := hv
  have hσ : σ u = u := by
    by_contra hn'
    have he : σ.symm u ≠ u := fun he => hn' ((congrArg σ he.symm).trans (σ.apply_symm_apply _))
    have hh := hmin _ he
    rw [h.1,σ.apply_symm_apply,hv'.deg] at hh
    omega
  have ha' : Agree G H univ u := fun _ _ hi _ _ hj => ha _ hi _ hj
  by_cases hne : x = y
  · subst y
    rw [ha'.same_leaf (show LeafAt G u x from hu) hv']
    exact ⟨SimpleGraph.Iso.refl⟩
  apply Rival.iso (σ := σ) (u := u) (x := x) (y := y)
  refine ⟨h,hu,hv,ha',hσ,hne,hmin,hk,hc.1,.inr (.inr ?_)⟩
  intro z hz
  obtain ⟨hu',hx',hy'⟩ := rest_mem.mp hz
  exact hc.2 z hu' hx' hy'

end

/-! ## Embedding the complement of a smallest component -/

section

variable {S : Finset V} {K : SimpleGraph V}

private def SectionAt (G : SimpleGraph V) (S A : Finset V) :=
  Piece G A S ∧ Linked G A ∧ A.Nonempty

private def Shortest (G : SimpleGraph V) (S A : Finset V) :=
  SectionAt G S A ∧ ∀ D, SectionAt G S D → A.card ≤ D.card

omit [Fintype V] in
private lemma SectionAt.apart (ha : SectionAt G S A) (hb : SectionAt G S B) (hne : A ≠ B) :
    Disjoint A B := (ha.1.aligned hb.1 ha.2.1 hb.2.1).resolve_left hne

private lemma cycle_hit (f : V ≃ V) (P : V → Prop) (hi : P i)
    (hs : ∀ j, P j → P (f j)) : ∃ j, P j ∧ f j = i := by
  let M := univ.filter P
  have he : M.image f = M := eq_of_subset_of_card_le (by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,hs _ (mem_filter.mp hw).2⟩)
    (card_image_of_injective _ f.injective).ge
  obtain ⟨j,hj,e⟩ := mem_image.mp (he.symm ▸ (mem_filter.mpr ⟨mem_univ _,hi⟩ : i ∈ M) :
    i ∈ M.image f)
  exact ⟨_,(mem_filter.mp hj).2,e⟩

/-- The two graphs already agree on S. An embedding of the complement
of one component is required to fix the boundary pointwise. -/
private structure Hole (G H : SimpleGraph V) (S A : Finset V) (f : V ≃ V) : Prop where
  piece : SectionAt G S A
  same : CopyPart G S H (Equiv.refl V)
  fixed : ∀ i ∉ S, f i = i
  copy : CopyPart G Aᶜ H f

private lemma Hole.mem (h : Hole G H S A f) (i) : i ∈ S ↔ f i ∈ S := by
  by_cases hi : i ∈ S
  · exact iff_of_true hi (Classical.byContradiction fun hn => hn ((f.injective (h.fixed _ hn)).symm ▸ hi))
  rw [h.fixed _ hi]

private lemma Hole.forward (h : Hole G H S A f) (hc : SectionAt G S C) (hn : C ≠ A) :
    C.image f ⊆ S ∧ Linked G (C.image f) := by
  have hs : C.image f ⊆ S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (h.mem _).mp (hc.1.1 hi)
  refine ⟨hs,?_⟩
  have hf : CopyPart G C G f := by
    intro i hi j hj
    have ht := disjoint_left.mp (hc.apart h.piece hn)
    exact (h.copy _ (mem_compl.mpr (ht hi)) _ (mem_compl.mpr (ht hj))).trans
      (h.same _ ((h.mem _).mp (hc.1.1 hi)) _ ((h.mem _).mp (hc.1.1 hj))).symm
  exact hf.image.linked_part hc.2.1

private lemma Hole.fills (h : Hole G H S A f) (hb : Shortest G S B)
    (hi : i ∉ A) (hi' : f i ∈ B) :
    ∃ C, Shortest G S C ∧ C ≠ A ∧ i ∈ C ∧ C.image f = B := by
  obtain ⟨C,hc,hl,hp⟩ := component_at G ((h.mem _).mpr (hb.1.1.1 hi'))
  have hd : SectionAt G S C := ⟨hp,hl,i,hc⟩
  have he : C ≠ A := fun e => hi (e ▸ hc)
  obtain ⟨hs,hf⟩ := h.forward hd he
  have hm : C.image f = B := eq_of_subset_of_card_le
    (hf.within hb.1.1 hs (mem_image_of_mem _ hc) hi') (by
      rw [card_image_of_injective _ f.injective]
      exact hb.2 _ hd)
  have hcard : C.card = B.card := (card_image_of_injective _ f.injective).symm.trans
    (congrArg card hm)
  exact ⟨_,⟨hd,fun _ hh => hcard.le.trans (hb.2 _ hh)⟩,he,hc,hm⟩

private lemma Hole.gap (h : Hole G H S A f) (ha : Shortest G S A) :
    Shortest G S (A.image f) := by
  by_contra hn
  let P := fun i => ∃ B, Shortest G S B ∧ i ∈ B
  have miss (B) (hb : Shortest G S B) : ∃ i ∉ A, f i ∈ B := by
    by_contra! hh
    have hs : B ⊆ A.image f := by
      intro i hi
      obtain ⟨j,rfl⟩ := f.surjective i
      exact mem_image_of_mem _ (Classical.byContradiction fun h => hh _ h hi)
    exact hn ((eq_of_subset_of_card_le hs (by
      rw [card_image_of_injective _ f.injective]; exact ha.2 _ hb.1)) ▸ hb)
  have hs (j) (hj : P j) : P (f.symm j) ∧ f.symm j ∉ A := by
    obtain ⟨B,hb,hj⟩ := hj
    obtain ⟨i,hi,hi'⟩ := miss B hb
    obtain ⟨C,hc,hne,_,rfl⟩ := h.fills hb hi hi'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    rw [f.symm_apply_apply]
    exact ⟨⟨_,hc,hl⟩,disjoint_left.mp (hc.1.apart ha.1 hne) hl⟩
  obtain ⟨i,hi⟩ := ha.1.2.2
  obtain ⟨j,hj,he⟩ := cycle_hit f.symm P (i := i) ⟨_,ha,hi⟩ (fun _ h => (hs _ h).1)
  exact (hs _ hj).2 (he.symm ▸ hi)

end

/-! ## Following a component around a finite orbit -/

section

variable {S : Finset V} {K : SimpleGraph V} {e : V ≃ V}

omit [Fintype V] in
private lemma image_test (f : V ≃ V) (A : Finset V) (i : V) : f i ∈ A.image f ↔ i ∈ A := by simp

private lemma Hole.carries (h : Hole G H S A f) (ha : Shortest G S A)
    (hc : Shortest G S C) (hn : C ≠ A) : Shortest G S (C.image f) := by
  have hb := h.gap ha
  obtain ⟨hs,hl⟩ := h.forward hc.1 hn
  have hp : Piece G (C.image f) S := by
    refine ⟨hs,?_⟩
    intro i hi j hj he
    obtain ⟨i,hci,rfl⟩ := mem_image.mp hi
    obtain ⟨j,rfl⟩ := f.surjective j
    have hi' := disjoint_left.mp (hc.1.apart ha.1 hn) hci
    have hj' : j ∉ A := fun e => hi' ((image_test f A i).mp
      (hb.1.1.2 _ (mem_image_of_mem _ e) _ ((h.mem _).mp (hc.1.1.1 hci)) he.symm))
    have he' := (h.same _ ((h.mem _).mp (hc.1.1.1 hci)) _ hj).mp he
    exact mem_image_of_mem _ (hc.1.1.2 _ hci _ ((h.mem _).mpr hj)
      ((h.copy _ (mem_compl.mpr hi') _ (mem_compl.mpr hj')).mpr he'))
  refine ⟨⟨hp,hl,hc.1.2.2.image _⟩,?_⟩
  rw [card_image_of_injective _ f.injective]
  exact hc.2

private lemma Hole.fills_back (h : Hole G H S A f) (ha : Shortest G S A)
    (hc : Shortest G S C) (hn : C ≠ A.image f) :
    ∃ D, Shortest G S D ∧ D ≠ A ∧ D.image f = C := by
  obtain ⟨i,hi⟩ := hc.1.2.2
  obtain ⟨i,rfl⟩ := f.surjective i
  have hi' := disjoint_left.mp (hc.1.apart (h.gap ha).1 hn) hi
  obtain ⟨D,hd,hne,_,he⟩ := h.fills hc (mt (image_test f A i).mpr hi') hi
  exact ⟨_,hd,hne,he⟩

private structure Segment (G H : SimpleGraph V) (S A B : Finset V) (f : V ≃ V) : Prop where
  mat : Moves G A H B f
  rim : ∀ i ∈ A, ∀ j ∉ S, G.Adj i j ↔ H.Adj (f i) j

omit [Fintype V] in
private lemma Segment.rev (h : Segment G H S A B f) : Segment H G S B A f.symm :=
  ⟨h.mat.inverse,fun i hi j hj => by
    simpa using (h.rim _ ((h.mat.inverse.mem _).mp hi) _ hj).symm⟩

omit [Fintype V] in
private lemma Segment.thenSeg (h : Segment G H S A B f) (h' : Segment H K S B C g) :
    Segment G K S A C (f.trans g) :=
  ⟨h.mat.thenMove h'.mat,fun _ hi _ hj =>
    (h.rim _ hi _ hj).trans (h'.rim _ ((h.mat.mem _).mp hi) _ hj)⟩

private lemma Hole.segment (h : Hole G H S A f) (hc : SectionAt G S C) (hn : C ≠ A) :
    Segment G H S C (C.image f) f := by
  have hs (i) (hi : i ∈ C) : i ∈ Aᶜ := mem_compl.mpr (disjoint_left.mp (hc.apart h.piece hn) hi)
  refine ⟨h.copy.image.part (fun _ hi => hs _ hi),?_⟩
  intro i hi j hj
  have hh := h.copy _ (hs _ hi) j (mem_compl.mpr (mt (@h.piece.1.1 _) hj))
  rwa [h.fixed _ hj] at hh

private lemma Hole.paste (h : Hole G H S A f) (hd : MatchDeck G H σ)
    (hg : Segment G H S A (A.image f) g) : Nonempty (G ≃g H) := by
  refine hd.paste (f := g) (g := f) hg.mat.adj
    (fun _ hi _ hj => (h.copy _ (mem_compl.mpr hi) _ (mem_compl.mpr hj)).mp) ?_ ?_
  · intro i hi j hj he
    exact hj ((image_test f A j).mp (he ▸ (hg.mat.mem _).mp hi))
  intro i hi j hj he
  have hs : j ∉ S := fun h' => hj (h.piece.1.2 _ hi _ h' he)
  rw [h.fixed _ hs]
  exact (hg.rim _ hi _ hs).mp he

/-- Two full placements omitting equally small components. If a third
placement identifies one missing component with the other, the forced
correspondence continues around an orbit until the first gap is filled. -/
private lemma Hole.thread (h : Hole G H S A f) (hd : MatchDeck G H σ)
    (ha : Shortest G S A) (hb : Shortest G S B)
    (hk : Hole G H S B g) (he : Segment G H S B (A.image f) e) :
    Nonempty (G ≃g H) := by
  by_contra hn
  let P := fun i => ∃ C, Shortest G S C ∧ i ∈ C ∧ ∃ t, Segment G G S A C t
  let r := g.trans f.symm
  have hs (i) (hi : P i) : P (r i) ∧ r i ∉ A := by
    obtain ⟨C,hc,hi,t,ht⟩ := hi
    have hne : C ≠ B := by
      intro eq
      subst C
      exact hn (h.paste hd (ht.thenSeg he))
    have hj := hk.segment hc.1 hne
    have hne' : C.image g ≠ A.image f := by
      intro eq
      rw [eq] at hj
      exact hn (h.paste hd (ht.thenSeg hj))
    obtain ⟨D,hd',hneq,heq⟩ := h.fills_back ha (hk.carries hb hc hne) hne'
    have hm := h.segment hd'.1 hneq
    rw [heq] at hm
    have hz := (ht.thenSeg hj).thenSeg hm.rev
    have hi' : r i ∈ D := (hm.rev.mat.mem _).mp ((hj.mat.mem _).mp hi)
    exact ⟨⟨_,hd',hi',_,hz⟩,disjoint_left.mp (hd'.1.apart ha.1 hneq) hi'⟩
  obtain ⟨i,hi⟩ := ha.1.2.2
  have hp : P i := ⟨_,ha,hi,Equiv.refl _,reflexive G A,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨j,hj,hji⟩ := cycle_hit r P hp (fun _ h' => (hs _ h').1)
  exact (hs _ hj).2 (hji.symm ▸ hi)

end

/-! ## Identifying a cut vertex from the size of the visible part -/

section

variable {m t : ℕ} {S : Finset V}

/-- The separated parts of the remainder are bounded in size, and the
total size is still more than twice this bound after one small omission. -/
private structure Hub (G : SimpleGraph V) (U : Finset V) (z : V) (m t : ℕ) : Prop where
  linked : Linked G U
  center : z ∈ U
  small : ∀ D ⊆ U.erase z, Linked G D → D.card ≤ m
  size : 2 * m + t < U.card

omit [Fintype V] in
private lemma Hub.locate (h : Hub G U z m t) (ha : SectionAt G (U.erase z) A) (ht : A.card ≤ t)
    (hf : CopyPart G (U \ A) G f) (hs : ∀ i ∈ U \ A, f i ∈ U) : f z = z := by
  by_contra hn
  obtain ⟨B,hB,hb,hw⟩ : ∃ B, Piece G B (U.erase z) ∧ B.card ≤ m ∧
      (f.symm z ∈ U → f.symm z ∈ B) := by
    by_cases he : f.symm z ∈ U
    · have he' : f.symm z ≠ z := fun e => hn (f.symm_apply_eq.mp e).symm
      obtain ⟨B,hb,hl,hp⟩ := component_at G (mem_erase.mpr ⟨he',he⟩)
      exact ⟨B,hp,h.small _ hp.1 hl,fun _ => hb⟩
    exact ⟨∅,⟨empty_subset _,by simp⟩,by simp,fun h => (he h).elim⟩
  let T := U \ (A ∪ B)
  have hc := ha.1.union_piece hB
  have hl : Linked G T := h.linked.remainder h.center hc
  have hs₁ : T ⊆ U \ A := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hi,fun e => hj (mem_union_left _ e)⟩
  have hs₂ : T.image f ⊆ U.erase z := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    refine mem_erase.mpr ⟨?_,hs _ (hs₁ hi)⟩
    intro he
    have hfi := f.symm_apply_eq.mpr he.symm
    exact (mem_sdiff.mp hi).2 (mem_union_right _ (hfi ▸ hw (hfi.symm ▸ (mem_sdiff.mp hi).1)))
  have hh := h.small _ hs₂ ((hf.image.part hs₁).linked_part hl)
  rw [card_image_of_injective _ f.injective] at hh
  have hu : T.card + (A ∪ B).card = U.card :=
    card_sdiff_add_card_eq_card (hc.1.trans (erase_subset _ _))
  have := card_union_le A B
  have := h.size
  omega

omit [Fintype V] in
private lemma Hub.two (h : Hub G U z m t) (ha : SectionAt G (U.erase z) A) (ht : A.card ≤ t) :
    2 ≤ (nbr G (U \ A) z).card := by
  let T := U.erase z \ A
  have hc : T.card + A.card + 1 = U.card :=
    (congrArg (· + 1) (card_sdiff_add_card_eq_card ha.1.1)).trans (card_erase_add_one h.center)
  have hm := h.small _ ha.1.1 ha.2.1
  have hp := card_pos.mpr ha.2.2
  have hh := h.size
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨C,hci,hl,hp⟩ := component_at G (mem_sdiff.mp hi).1
  have hca := (hp.aligned ha.1 hl ha.2.1).resolve_left
    (fun e => (mem_sdiff.mp hi).2 (e ▸ hci))
  have hs := h.small _ hp.1 hl
  obtain ⟨j,hj,hj'⟩ := not_subset.mp
    (show ¬ T ⊆ C from fun he => by have := card_le_card he; omega)
  have side (D : Finset V) (hd : Piece G D (U.erase z)) (hd' : D.Nonempty) :
      ∃ v ∈ D, G.Adj z v := by
    obtain ⟨v,hv⟩ := hd'
    obtain ⟨a,ha,b,hb,hb',hab⟩ := h.linked.out (hd.1.trans (erase_subset _ _))
      hv h.center (fun he => (mem_erase.mp (hd.1 he)).1 rfl)
    have he : b = z := Classical.byContradiction fun he =>
      hb' (hd.2 _ ha _ (mem_erase.mpr ⟨he,hb⟩) hab)
    exact ⟨a,ha,he ▸ hab.symm⟩
  obtain ⟨a,ha',he⟩ := side _ hp ⟨_,hci⟩
  obtain ⟨b,hb',he'⟩ := side _ (ha.1.union_piece hp).inverse
    ⟨j,mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,by
      rw [mem_union]; exact not_or.mpr ⟨(mem_sdiff.mp hj).2,hj'⟩⟩⟩
  obtain ⟨hb₁,hb₂⟩ := mem_sdiff.mp hb'
  exact at_least_two (mem_sdiff.mpr ⟨(mem_erase.mp (hp.1 ha')).2,disjoint_left.mp hca ha'⟩)
    (mem_sdiff.mpr ⟨(mem_erase.mp hb₁).2,fun e => hb₂ (mem_union_left _ e)⟩)
    (fun e => hb₂ (mem_union_right _ (e ▸ ha'))) he he'

end

/-! ## Counting proper probes in which the leaf edge may be isolated -/

section

variable {K : SimpleGraph V} {l : V}

private structure Soft (G : SimpleGraph V) (A : Finset V) (u x : V) : Prop where
  leaf : u ∈ A
  parent : x ∈ A
  high : ∀ i ∈ A, i ≠ u → i ≠ x → 2 ≤ (nbr G A i).card

private lemma Soft.detect (ha : Soft G A u x) (hu : (H.neighborSet l).ncard = 1)
    (hf : CopyPart G A H f) (hi : i ∈ A) (he : f i = l) : i = u ∨ i = x := by
  by_contra! hn
  have hc : (nbr G A i).image f ⊆ nbr H univ l := by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    obtain ⟨hw,ha'⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,he ▸ (hf _ hi _ hw).mp ha'⟩
  have hh := card_le_card hc
  rw [card_image_of_injective _ f.injective,nbr_all,hu] at hh
  exact (ha.high _ hi hn.1 hn.2).not_gt (Nat.lt_succ_of_le hh)

private lemma Soft.split (ha : Soft G A u x) (hu : LeafAt G u x)
    (ht : (H.neighborSet l).ncard = 1) (hs : ¬ Sound G A u) :
    tally (CopyPart G A H) = 2 * tally (pointed (CopyPart G A H) u l) +
      tally (fun f => CopyPart G A H f ∧ Omit A l f) := by
  have hx (i) (hi : i ∈ A) : G.Adj x i ↔ i = u := by
    refine ⟨fun he => ?_,fun e => e.symm ▸ hu.edge.symm⟩
    by_contra hn
    apply hs
    refine ⟨ha.leaf,fun j hj hj' => ?_⟩
    by_cases hjx : j = x
    · subst j
      exact at_least_two hi ha.leaf hn he hu.edge.symm
    exact ha.high _ hj hj' hjx
  have hf (i) (hi : i ∈ A) : Equiv.swap u x i ∈ A := by
    by_cases h : i = u
    · simpa [h] using ha.parent
    by_cases h' : i = x
    · simpa [h'] using ha.leaf
    rwa [Equiv.swap_apply_of_ne_of_ne h h']
  have hw : CopyPart G A G (Equiv.swap u x) := by
    intro i hi j hj
    by_cases hiu : i = u
    · rw [hiu,Equiv.swap_apply_left,hx _ (hf _ hj),hu]
      exact ⟨fun e => by simp [e],fun e => (Equiv.swap u x).injective
        (e.trans (Equiv.swap_apply_right _ _).symm)⟩
    by_cases hix : i = x
    · rw [hix,Equiv.swap_apply_right,hu,hx _ hj]
      exact ⟨fun e => by simp [e],fun e => (Equiv.swap u x).injective
        (e.trans (Equiv.swap_apply_left _ _).symm)⟩
    rw [Equiv.swap_apply_of_ne_of_ne hiu hix]
    by_cases hju : j = u
    · rw [hju,Equiv.swap_apply_left,G.adj_comm i u,G.adj_comm i x,hu,hx _ hi]
      exact iff_of_false hix hiu
    by_cases hjx : j = x
    · rw [hjx,Equiv.swap_apply_right,G.adj_comm i u,G.adj_comm i x,hu,hx _ hi]
      exact iff_of_false hiu hix
    rw [Equiv.swap_apply_of_ne_of_ne hju hjx]
  have hswap : tally (pointed (CopyPart G A H) u l) =
      tally (pointed (CopyPart G A H) x l) := by
    let e : (V ≃ V) ≃ (V ≃ V) :=
      ⟨fun g => (Equiv.swap u x).trans g,fun g => (Equiv.swap u x).trans g,
        by intro; ext; simp,by intro; ext; simp⟩
    apply tally_equiv e
    intro g
    have he : e g x = g u := by simp [e]
    simp only [pointed,he]
    have hm (f : V ≃ V) (h : CopyPart G A H f) : CopyPart G A H (e f) :=
      fun _ hi _ hj => (hw _ hi _ hj).trans (h _ (hf _ hi) _ (hf _ hj))
    have ee : e (e g) = g := by ext; simp [e]
    exact and_congr ⟨hm _,fun h => ee ▸ hm _ h⟩ Iff.rfl
  rw [two_mul]
  conv => rhs; lhs; rhs; rw [hswap]
  unfold tally
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases h : CopyPart G A H f
  swap
  · simp [h,pointed]
  have e : Omit A l f ↔ f u ≠ l ∧ f x ≠ l := by
    refine ⟨fun hs => ⟨hs _ ha.leaf,hs _ ha.parent⟩,fun hh i hi he => ?_⟩
    rcases ha.detect ht h hi he with rfl|rfl
    · exact hh.1 he
    exact hh.2 he
  by_cases he : f u = l
  · have he' : f x ≠ l := fun ex => hu.ne (f.injective (he.trans ex.symm))
    simp [pointed,e,h,he,he']
  by_cases he' : f x = l <;> simp [pointed,e,h,he,he']

private lemma MatchDeck.soft (hd : MatchDeck G H σ) (ha : Soft G A u x)
    (hu : LeafAt G u x) (hs : A ≠ univ) :
    tally (pointed (CopyPart G A G) u u) = tally (pointed (CopyPart G A H) u (σ u)) := by
  by_cases hh : Sound G A u
  · exact hd.marked hs hh hu.deg
  have e : tally (CopyPart G A G) = tally (CopyPart G A H) :=
    hd.raw hs (fun _ _ => copy_iff G)
  rw [ha.split hu hu.deg hh,ha.split hu ((hd.1 _).symm.trans hu.deg) hh,
    hd.avoiding A u (P := CopyPart G A G) (Q := CopyPart G A H) (fun _ _ => copy_iff G)] at e
  omega

end

section

variable {K : SimpleGraph V} {e : V ≃ V} {l : V}

omit [Fintype V] in
private lemma Soft.equiv_x (ha : Soft G A u x) (hb : Soft G B u x) (hu : LeafAt G u x)
    (hl : LeafAt K l x) (hh : Duo G A B u K l e f) : e x = x := by
  have h₁ := (hh.1.1 _ ha.leaf _ ha.parent).mp hu.edge
  have h₂ := (hh.2.1 _ hb.leaf _ hb.parent).mp hu.edge
  rw [hh.1.2] at h₁
  rw [hh.2.2] at h₂
  exact f.injective (((hl _).mp h₂).trans ((hl _).mp h₁).symm)

private lemma Soft.see (ha : Soft G A u x) (hb : Soft G B u x) (hu : LeafAt G u x)
    (ht : 2 ≤ (G.neighborSet x).ncard) (hab : A ∪ B = univ)
    (he : e u = u) (he' : e x = x) (hl : LeafAt K u x) :
    Sees (see_both G A B K e) (A ∪ B.image e) u u := by
  rintro f ⟨hf,hg⟩ i hi h
  have hnu : f x ≠ u := by
    intro hh
    have hm (A) (hA : Soft G A u x) (g : V ≃ V) (hg : CopyPart G A K g)
        (hk : g x = u) (i) (hi : i ∈ A) (ha : G.Adj x i) : i = u := by
      have h₁ := (hg _ hA.parent _ hi).mp ha
      have h₂ := (hg _ hA.parent _ hA.leaf).mp hu.edge.symm
      rw [hk] at h₁ h₂
      exact g.injective (((hl _).mp h₁).trans ((hl _).mp h₂).symm)
    have hs : G.neighborSet x ⊆ {u} := by
      intro j hj
      rcases mem_union.mp (show j ∈ A ∪ B by rw [hab]; simp) with hj'|hj'
      · exact hm _ ha _ hf hh j hj' hj
      exact hm _ hb _ hg (by rw [Equiv.trans_apply,he',hh]) j hj' hj
    have hl' := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [Set.ncard_singleton] at hl'
    omega
  rcases mem_union.mp hi with hi|hi
  · simpa [(ha.detect hl.deg hf hi h).resolve_right (fun eq => hnu (eq ▸ h))] using h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rcases hb.detect hl.deg hg hj h with rfl|rfl
  · simpa only [he] using h
  exact (hnu (he' ▸ h)).elim

private lemma Aligned.soft_duo (h : Aligned G H σ U u x) (ha : Soft G A u x) (hb : Soft G B u x)
    (hab : A ∪ B = univ) (hs : A ∪ B.image e ≠ univ) :
    tally (Duo G A B u G u e) = tally (Duo G A B u H u e) := by
  by_cases he : e u = u
  swap
  · rw [duo_zero he,duo_zero he]
  by_cases he' : e x = x
  swap
  · have hz (K : SimpleGraph V) (hk : LeafAt K u x) : tally (Duo G A B u K u e) = 0 :=
      sum_eq_zero (fun _ _ => if_neg fun hh => he' (ha.equiv_x hb h.leaf hk hh))
    rw [hz G h.leaf,hz H h.leaf']
  rw [see_both_eq he,see_both_eq he]
  have ht := h.thick _ h.leaf.ne.symm
  have hh := h.deck.point (P := see_both G A B G e) (Q := see_both G A B H e)
    hs (mem_union_left _ ha.leaf) (by
      intro f g hc
      have h₁ : Concord G H A f g := hc.sub subset_union_left
      have h₂ : Concord G H B (e.trans f) (e.trans g) := fun _ hi _ hj =>
        hc _ (mem_union_right _ (mem_image_of_mem _ hi)) _ (mem_union_right _ (mem_image_of_mem _ hj))
      exact and_congr (copy_iff G h₁) (copy_iff G h₂))
    (ha.see hb h.leaf ht hab he he' h.leaf)
    (by rw [h.at_u]; exact ha.see hb h.leaf ht hab he he' h.leaf')
  rwa [h.at_u] at hh

private lemma Aligned.soft_span (h : Aligned G H σ U u x) (ha : Soft G A u x) (hb : Soft G B u x)
    (ha' : A ≠ univ) (hb' : B ≠ univ) (hab : A ∪ B = univ) :
    ∃ e f : V ≃ V, A ∪ B.image e = univ ∧ Duo G A B u H u e f := by
  let F := fun e => tally (Duo G A B u G u e)
  let L := fun e => tally (Duo G A B u H u e)
  have eq : ∑ e, F e = ∑ e, L e := by
    unfold F L Duo
    rw [convolution,convolution,h.deck.soft ha h.leaf ha',h.deck.soft hb h.leaf hb',h.at_u]
  by_contra! hn
  have zero (e : V ≃ V) (he : A ∪ B.image e = univ) : L e = 0 :=
    sum_eq_zero (fun f _ => if_neg (hn e f he))
  apply eq.symm.not_lt
  apply sum_lt_sum
  · intro e _
    by_cases he : A ∪ B.image e = univ
    · rw [zero e he]; exact Nat.zero_le _
    exact (h.soft_duo ha hb hab he).ge
  refine ⟨Equiv.refl V,mem_univ _,?_⟩
  rw [zero _ (by simpa using hab)]
  exact duo_id _ _ _ _

end

/-! ## Reconstruction at a cut vertex with a bound on all component sizes -/

section

variable {m t : ℕ}

private lemma Aligned.core_soft (h : Aligned G H σ U u x) (hh : Hub G U z m t)
    (ha : SectionAt G (U.erase z) A) (ht : A.card ≤ t) : Soft G Aᶜ u x := by
  have hs := ha.1.1.trans (erase_subset _ _)
  refine ⟨mem_compl.mpr (fun he => ((h.part _).mp (hs he)).1 rfl),
    mem_compl.mpr (fun he => ((h.part _).mp (hs he)).2 rfl),?_⟩
  intro i hi hiu hix
  by_cases hiz : i = z
  · subst i
    have ht' : U \ A ⊆ Aᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    exact (hh.two ha ht).trans (card_le_card (nbr_le _ _ ht'))
  have hp : nbr G univ i ⊆ nbr G Aᶜ i := by
    intro j hj
    have he := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_compl.mpr (fun h' => mem_compl.mp hi
      (ha.1.2 _ h' _ (mem_erase.mpr ⟨hiz,(h.part _).mpr ⟨hiu,hix⟩⟩) he.symm)),he⟩
  exact (h.thick _ hiu).trans ((nbr_all _ _).ge.trans (card_le_card hp))

private lemma Aligned.at_hub (h : Aligned G H σ U u x) (hh : Hub G U z m t)
    (ha : SectionAt G (U.erase z) A) (ht : A.card ≤ t)
    (hf : CopyPart G Aᶜ H f) (hfu : f u = u) : Hole G H (U.erase z) A f := by
  have hsoft := h.core_soft hh ha ht
  have he := hfu.trans h.at_u.symm
  have hx := h.parent hsoft.leaf hsoft.parent hf he
  have hs := h.holds he hx
  have hz : f z = z := by
    apply hh.locate ha ht
    · intro i hi j hj
      exact (hf _ (mem_compl.mpr (mem_sdiff.mp hi).2) _
        (mem_compl.mpr (mem_sdiff.mp hj).2)).trans (h.shape
          ((hs _).mp (mem_sdiff.mp hi).1) ((hs _).mp (mem_sdiff.mp hj).1)).symm
    exact fun _ hi => (hs _).mp (mem_sdiff.mp hi).1
  refine ⟨ha,fun _ hi _ hj => h.shape (mem_erase.mp hi).2 (mem_erase.mp hj).2,?_,hf⟩
  intro i hi
  by_cases hiu : i = u
  · rwa [hiu]
  by_cases hix : i = x
  · rwa [hix]
  have hiz : i = z := Classical.byContradiction (fun e => hi (mem_erase.mpr
    ⟨e,(h.part _).mpr ⟨hiu,hix⟩⟩))
  rwa [hiz]

private lemma SectionAt.proper (ha : SectionAt G U A) : Aᶜ ≠ univ := by
  obtain ⟨i,hi⟩ := ha.2.2
  exact fun he => mem_compl.mp (show i ∈ Aᶜ by rw [he]; simp) hi

private lemma Aligned.hub_pair (h : Aligned G H σ U u x) (hh : Hub G U z m t)
    (ha : Shortest G (U.erase z) A) (hb : SectionAt G (U.erase z) B)
    (hne : A ≠ B) (hbt : B.card ≤ t) : Nonempty (G ≃g H) := by
  have hat := (ha.2 _ hb).trans hbt
  have hcup : Aᶜ ∪ Bᶜ = univ := by
    apply eq_univ_of_forall
    intro i
    by_cases hi : i ∈ A
    · exact mem_union_right _ (mem_compl.mpr (disjoint_left.mp (ha.1.apart hb hne) hi))
    exact mem_union_left _ (mem_compl.mpr hi)
  obtain ⟨e,f,hcover,⟨⟨hf,hfu⟩,hg,hgu⟩⟩ := h.soft_span (h.core_soft hh ha.1 hat)
    (h.core_soft hh hb hbt) ha.1.proper hb.proper hcup
  have hm := h.at_hub hh ha.1 hat hf hfu
  have hk := h.at_hub hh hb hbt hg hgu
  obtain ⟨i,hi⟩ := ha.1.2.2
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_union.mp
    (show i ∈ Aᶜ ∪ Bᶜ.image e by rw [hcover]; simp)).resolve_left (fun h => mem_compl.mp h hi))
  obtain ⟨C,hc,hne',_,he⟩ := hk.fills (hm.gap ha) (mem_compl.mp hj) (mem_image_of_mem _ hi)
  have ht := hk.segment hc.1 hne'
  rw [he] at ht
  have hct := (hc.2 _ hb).trans hbt
  have h₁ := h.deck.soft (h.core_soft hh hc.1 hct) h.leaf hc.1.proper
  rw [h.at_u] at h₁
  have h₂ : 0 < tally (pointed (CopyPart G Cᶜ G) u u) := by
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl _,mem_univ _,by
      rw [if_pos (show pointed (CopyPart G Cᶜ G) u u (Equiv.refl _) from
        ⟨fun _ _ _ _ => Iff.rfl,rfl⟩)]
      decide⟩
  rw [h₁] at h₂
  obtain ⟨g,hg',hg''⟩ := count_pos h₂
  exact hm.thread h.deck ha hc (h.at_hub hh hc.1 hct hg' hg'') ht

end

section

private lemma Aligned.thirds (h : Aligned G H σ U u x) (hl : Linked G U)
    (hz : z ∈ U) (hn : 1 < U.card)
    (hs : ∀ D ⊆ U.erase z, (G.induce (↑D : Set V)).Connected →
      3 * D.card ≤ (U.erase z).card) : Nonempty (G ≃g H) := by
  let S := U.erase z
  let m := S.card / 3
  have he : S.card + 1 = U.card := card_erase_add_one hz
  have hh : Hub G U z m m := by
    refine ⟨hl,hz,?_,by unfold m; omega⟩
    intro D hd hd'
    rcases D.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simp
    have h₁ : 3 * D.card ≤ S.card := hs _ hd (hd'.connected hv)
    unfold m
    omega
  let F := S.powerset.filter (SectionAt G S)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨C,hc,hc',hp⟩ := component_at G hi
  have hF : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hp.1,hp,hc',i,hc⟩
  obtain ⟨A,ha,hA⟩ := exists_min_image F card ⟨C,hF⟩
  have ha' : Shortest G S A := ⟨(mem_filter.mp ha).2,
    fun _ h' => hA _ (mem_filter.mpr ⟨mem_powerset.mpr h'.1.1,h'⟩)⟩
  have hm := hh.small _ ha'.1.1.1 ha'.1.2.1
  obtain ⟨j,hj,hj'⟩ := not_subset.mp
    (show ¬ S ⊆ A from fun e => by have := card_le_card e; unfold m at hm; omega)
  obtain ⟨B,hb,hb',hq⟩ := component_at G hj
  exact h.hub_pair hh ha' ⟨hq,hb',_,hb⟩ (fun h => hj' (h.symm ▸ hb)) (hh.small _ hq.1 hb')

/-- Remove a leaf and its support. If a further vertex deletion leaves
each component with at most a third of the remaining vertices, the deck
determines the graph. No excluded minor assumption is required. -/
theorem balanced_cut_reconstruction {z : V} (hn : 5 ≤ Fintype.card V)
    (hg : G.Connected) (hd : SameDeck G H)
    (hu : (G.neighborSet u).ncard = 1) (hx : G.Adj u x)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard) (hz : z ≠ u ∧ z ≠ x)
    (hs : let S := ((Finset.univ.erase u).erase x).erase z
          ∀ D ⊆ S, (G.induce (↑D : Set V)).Connected → 3 * D.card ≤ S.card) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ,h⟩ := match_deck (by omega) hd
  by_cases hc : (G.induce {i | i ≠ u ∧ i ≠ x}).Connected
  swap
  · exact h.support_cut (by omega) hg hu hx hmin hc
  obtain ⟨y,hy⟩ := exists_parent hu
  have he := (hy x).mp hx
  subst y
  obtain ⟨K,τ,⟨e⟩,h'⟩ := h.pin_support hy hmin
  rw [outside_connected] at hc
  have h₁ := card_erase_add_one (mem_univ u)
  have h₂ := card_erase_add_one (mem_erase.mpr ⟨hx.ne',mem_univ x⟩ : x ∈ univ.erase u)
  rw [card_univ] at h₁
  obtain ⟨g⟩ := h'.thirds (connected_linked hc) ((h'.part z).mpr hz) (by omega) hs
  exact ⟨g.trans e⟩

end

/-! ## Connected subsets containing all occupied sites -/

section

variable {p q : V → V} {r s : V → T}

private lemma Crown.joined (h : Crown G univ C p r) (ha : A ⊆ C) (ht : A.card < C.card) :
    Linked G Aᶜ ↔ occupied C r ⊆ C \ A ∧ (G.induce (↑(C \ A) : Set V)).Connected := by
  obtain ⟨v,hv,hv'⟩ := not_subset.mp (show ¬ C ⊆ A from fun h => ht.not_ge (card_le_card h))
  have hs : C \ A ⊆ Aᶜ := fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have hp (ho : occupied C r ⊆ C \ A) (i) (hi : i ∈ Aᶜ) : p i ∈ C \ A := by
    by_cases he : i ∈ C
    · rw [h.fix _ he]
      exact mem_sdiff.mpr ⟨he,mem_compl.mp hi⟩
    exact ho (occ_mem.mpr ⟨h.proj _ (mem_univ _),h.alone he⟩)
  constructor
  · intro hl
    have ho : occupied C r ⊆ C \ A := by
      intro i hi
      obtain ⟨hi,hi'⟩ := occ_mem.mp hi
      refine mem_sdiff.mpr ⟨hi,?_⟩
      intro hiA
      obtain ⟨a,ha',he⟩ := (h.active_iff hi).mp hi'
      have he' := (h.locality (mem_univ a) ha' (mem_univ _) he.symm).symm.trans (h.fix _ hi)
      have hh := hl (fun j => p j = i) a (mem_compl.mpr fun h' => ha' (ha h')) he' (by
        intro j hj k _ hjk hp
        have hj' : j ∉ C := fun hc => mem_compl.mp hj (((h.fix _ hc).symm.trans hp).symm ▸ hiA)
        exact (h.locality (mem_univ _) hj' (mem_univ _) hjk).trans hp)
        v (mem_compl.mpr hv')
      exact hv' (((h.fix _ hv).symm.trans hh).symm ▸ hiA)
    have he : Linked G (C \ A) := by
      intro P i hi hi' hcl j hj
      have hm := hl (fun t => P (p t)) _ (hs hi) (by rwa [h.fix _ (mem_sdiff.mp hi).1]) (by
        intro a ha b hb he hp'
        by_cases eq : p a = p b
        · rwa [← eq]
        exact hcl _ (hp ho a ha) _ (hp ho b hb) ((h.cross eq).mp he).2.2 hp') _ (hs hj)
      rwa [h.fix _ (mem_sdiff.mp hj).1] at hm
    exact ⟨ho,he.connected (mem_sdiff.mpr ⟨hv,hv'⟩)⟩
  rintro ⟨ho,hl⟩ P i hi hi' hcl j hj
  have hcell (k) (hk : k ∈ C \ A) : cell univ p k ⊆ Aᶜ := by
    intro a ha'
    exact mem_compl.mpr fun ha'' => (mem_sdiff.mp hk).2
      (((h.fix _ (ha ha'')).symm.trans (in_cell.mp ha').2) ▸ ha'')
  have move (k) (hk : k ∈ C \ A) (a) (ha : a ∈ cell univ p k) (hp : P a) :
      ∀ b ∈ cell univ p k, P b := (h.fits k (mem_sdiff.mp hk).1).propagate
        (fun _ ha _ hb => hcl _ (hcell _ hk ha) _ (hcell _ hk hb)) ha hp
  have hi'' := move _ (hp ho _ hi) i (in_cell.mpr ⟨mem_univ _,rfl⟩) hi' _
    (h.fits _ (h.proj i (mem_univ _))).mem
  have hj' := connected_linked hl P _ (hp ho _ hi) hi''
    (fun _ ha _ hb => hcl _ (hs ha) _ (hs hb)) _ (hp ho _ hj)
  exact move _ (hp ho _ hj) _ (h.fits _ (h.proj j (mem_univ _))).mem hj' _
    (in_cell.mpr ⟨mem_univ _,rfl⟩)

private def traceCount (G : SimpleGraph V) (C M A : Finset V) :=
  (univ.filter fun f : V ≃ V => A.image f ⊆ C ∧ M ⊆ C \ A.image f ∧
    (G.induce (↑(C \ A.image f) : Set V)).Connected).card

private lemma Crown.trace (h : Crown G univ C p r) (ht : A.card < C.card) :
    traceCount G C (occupied C r) A =
    tally (fun f => Linked G (A.image f)ᶜ ∧ Retains Aᶜ C f) := by
  rw [traceCount,Finset.card_filter]
  apply sum_congr rfl
  intro f _
  have h₁ : Retains Aᶜ C f ↔ A.image f ⊆ C := by
    constructor
    · intro he j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_pull.mp ((mem_union.mp (show i ∈ Aᶜ ∪ pull f C from he.symm ▸ mem_univ _)).resolve_left
        fun h => mem_compl.mp h hi)
    intro hs
    apply eq_univ_of_forall
    intro i
    by_cases hi : i ∈ A
    · exact mem_union_right _ (mem_pull.mpr (hs (mem_image_of_mem _ hi)))
    exact mem_union_left _ (mem_compl.mpr hi)
  by_cases hs : A.image f ⊆ C
  · simp only [h₁,hs,true_and,and_true,h.joined hs (by rw [card_image_of_injective _ f.injective]; exact ht)]
  simp [h₁,hs]

private lemma MatchDeck.trace (h : MatchDeck G H σ) (hc : Crown G univ C p r) (hk : Crown H univ D q s)
    (he : C.card = D.card) (ha : A.Nonempty) (ht : A.card < C.card) :
    traceCount G C (occupied C r) A = traceCount H D (occupied D s) A := by
  rw [hc.trace ht,hk.trace (he ▸ ht)]
  apply h.retain hc hk he
  · obtain ⟨i,hi⟩ := ha
    exact fun hx => mem_compl.mp (show i ∈ Aᶜ from hx.symm ▸ mem_univ _) hi
  intro f g hg
  have hh : Moves G (A.image f)ᶜ H (A.image g)ᶜ (f.symm.trans g) := by
    constructor
    · intro i
      obtain ⟨i,rfl⟩ := f.surjective i
      simp
    intro i hi j hj
    obtain ⟨i,rfl⟩ := f.surjective i
    obtain ⟨j,rfl⟩ := f.surjective j
    simpa using hg i (by simpa using hi) j (by simpa using hj)
  exact ⟨hh.linked_part,hh.inverse.linked_part⟩

end

section

variable {p q : V → V} {r s : V → T} {M N : Finset V}

private lemma Moves.trace (hf : Moves G C H D f) (hm : ∀ i, i ∈ M ↔ f i ∈ N) :
    traceCount G C M A = traceCount H D N A := by
  let e : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun g => g.trans f,fun g => g.trans f.symm,by intro; ext; simp,by intro; ext; simp⟩
  apply card_equiv e
  intro g
  simp only [mem_filter,mem_univ,true_and]
  have hs (i) : i ∈ A.image g ↔ f i ∈ A.image (e g) := by
    obtain ⟨j,rfl⟩ := g.surjective i
    exact (image_test g A _).trans (image_test (e g) A _).symm
  have ht : A.image g ⊆ C ↔ A.image (e g) ⊆ D := by
    refine ⟨fun h i hi => ?_,fun h i hi => (hf.mem _).mpr (h ((hs _).mp hi))⟩
    obtain ⟨i,rfl⟩ := f.surjective i
    exact (hf.mem i).mp (h ((hs _).mpr hi))
  have hv : Moves G (C \ A.image g) H (D \ A.image (e g)) f := by
    refine ⟨fun i => by simp only [mem_sdiff,← hf.mem,← hs],?_⟩
    exact fun _ hi _ hj => hf.adj _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1
  have hn : M ⊆ C \ A.image g ↔ N ⊆ D \ A.image (e g) := by
    refine ⟨fun h i hi => ?_,fun h i hi => (hv.mem _).mpr (h ((hm _).mp hi))⟩
    obtain ⟨i,rfl⟩ := f.surjective i
    exact (hv.mem i).mp (h ((hm _).mpr hi))
  refine and_congr ht (and_congr hn ?_)
  have aux {I J : Finset V} {e : V ≃ V} {K L : SimpleGraph V} (hk : Moves K I L J e)
      (hl : (K.induce (↑I : Set V)).Connected) : (L.induce (↑J : Set V)).Connected := by
    obtain ⟨v,hv⟩ := hl.nonempty.some
    exact (hk.linked_part (connected_linked hl)).connected ((hk.mem v).mp hv)
  exact ⟨aux hv,aux hv.inverse⟩

private lemma Trade.trace (tr : Trade G C r H D s x y f) (hy : r y = tip) (hx : x ∈ occupied C r)
    (hd : MatchDeck G H σ) (g : Crown G univ C p r) (k : Crown H univ D q s)
    (he : C.card = D.card) (ha : A.Nonempty) (ht : A.card < C.card) :
    traceCount G C (occupied C r) A = traceCount G C (insert y ((occupied C r).erase x)) A := by
  rw [hd.trace g k he ha ht]
  symm
  apply tr.1.trace
  intro i
  rw [mem_insert,mem_erase,occ_mem,occ_mem,← tr.1.mem]
  by_cases hi : i = x
  · simp [hi,tr.lost hy,tr.2.2.2.1]
  by_cases hi' : i = y
  · simp [hi',tr.2.2.2.2.2.1,tr.2.2.1,(occ_mem.mp hx).2]
  by_cases hic : i ∈ C
  · simp [tr.2.2.2.2.2.2 i hic hi hi',hi,hi',hic]
  simp [hic,hi']

end

section

variable {M N : Finset V} {n : ℕ} {p q : V → V} {r s : V → T}

private def connectedSets (G : SimpleGraph V) (C M : Finset V) (n : ℕ) :=
  (C.powersetCard n).filter fun A => M ⊆ C \ A ∧ (G.induce (↑(C \ A) : Set V)).Connected

private lemma trace_factors (G : SimpleGraph V) (C M A : Finset V) :
    traceCount G C M A = (connectedSets G C M A.card).card *
      tally (fun f => A.image f = A) := by
  let L := connectedSets G C M A.card
  have H (B : Finset V) (hB : B ∈ L) :
      tally (fun f => A.image f = A) = tally (fun f => A.image f = B) := by
    obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq A B
      (mem_powersetCard.mp (mem_filter.mp hB).1).2.symm
    have he' : A.image e = B := by simpa [map_eq_image] using he
    let E : (V ≃ V) ≃ (V ≃ V) :=
      ⟨fun g => g.trans e,fun g => g.trans e.symm,by intro; ext; simp,by intro; ext; simp⟩
    apply tally_equiv E
    intro f
    have ht : A.image (E f) = (A.image f).image e := by rw [image_image]; rfl
    rw [ht,← he']
    refine ⟨fun h => by rw [h],fun h => ?_⟩
    ext i
    rw [← image_test e (A.image f) i,← image_test e A i,h]
  have heq := sum_congr (s₁ := L) rfl H
  rw [sum_const,smul_eq_mul] at heq
  rw [← show L = connectedSets G C M A.card from rfl,heq,traceCount,Finset.card_filter]
  unfold tally
  rw [sum_comm (s := L)]
  refine sum_congr rfl fun f _ => ?_
  have hs : A.image f ∈ L ↔ A.image f ⊆ C ∧ M ⊆ C \ A.image f ∧
      (G.induce (↑(C \ A.image f) : Set V)).Connected := by
    simp [L,connectedSets,card_image_of_injective _ f.injective]
  symm
  by_cases hf : A.image f ∈ L
  · rw [if_pos (hs.mp hf)]
    let t := fun B => @ite ℕ (A.image f = B) (Classical.propDecidable _) 1 0
    trans t (A.image f)
    · refine sum_eq_single_of_mem (f := t)
        (A.image f) hf ?_
      intro B _ hne
      simp [t,Ne.symm hne]
    simp [t]
  rw [if_neg (mt hs.mpr hf)]
  apply sum_eq_zero
  intro B hb
  exact if_neg (fun h : A.image f = B => hf (h.symm ▸ hb))

private lemma Trade.sets (tr : Trade G C r H D s x y f) (hy : r y = tip) (hx : x ∈ occupied C r)
    (hd : MatchDeck G H σ) (g : Crown G univ C p r) (k : Crown H univ D q s)
    (he : C.card = D.card) (hn : 0 < n) (ht : n < C.card) :
    (connectedSets G C (occupied C r) n).card =
      (connectedSets G C (insert y ((occupied C r).erase x)) n).card := by
  obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq ht.le
  subst n
  have h := tr.trace hy hx hd g k he (card_pos.mp hn) ht
  rw [trace_factors,trace_factors] at h
  have hh : 0 < tally (fun f => A.image f = A) :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl _,mem_univ _,by simp⟩
  exact Nat.eq_of_mul_eq_mul_right hh h

end

end

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ : V ≃ V}
  {C D : Finset V} {p q : V → V} {r s : V → T} {u x y : V}

private lemma Crown.span_bound (h : MatchDeck G H σ) (hc : Crown G univ C p r)
    (hd : Crown H univ D q s) (he : labels C r = labels D s) (hm : Many C r)
    (hn : Many D s) (hno : ¬ Align G C r H D s) :
    let M := C.filter fun x => ∃ v ∉ C, G.Adj x v
    let Γ := univ.filter fun f : V ≃ V => (∀ i, i ∈ C ↔ f i ∈ C) ∧
       ∀ i ∈ C, ∀ j ∈ C, G.Adj i j ↔ G.Adj (f i) (f j)
    let Δ := Γ.filter fun f => ∃ e : G ≃g G, ∀ i ∈ C, e i = f i
    2 ≤ M.card ∧ 2 ^ M.card * Δ.card ≤ 2 * Γ.card ∧
    (∀ x ∈ M, ∃ y ∈ C \ M, (∃ f ∈ Γ, f x = y) ∧
       (∀ n, 0 < n → n < C.card →
         (connectedSets G C M n).card = (connectedSets G C (insert y (M.erase x)) n).card) ∧
       ∀ f ∈ Γ, f x = y → ∃ i ∈ M, i ≠ x ∧ f i ≠ i) := by
  intro M Γ Δ
  have hΓ (f : V ≃ V) : f ∈ Γ ↔ Moves G C G C f := by
    dsimp [Γ]
    rw [mem_filter,and_iff_right (mem_univ _)]
    exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mem,h.adj⟩⟩
  have hcΓ : Γ.card = coreCount G C G C := by
    have hΓ' : Γ = univ.filter (Moves G C G C) := by
      ext i
      rw [hΓ,mem_filter,and_iff_right (mem_univ _)]
    rw [hΓ',Finset.card_filter]
    rfl
  have hcΔ : Δ.card ≤ stabilizerCount G C r := by
    let K := Test G C (occupied C r) ∅ r G C r
    have hh : Δ ⊆ univ.filter K := by
      intro f hf
      obtain ⟨hf,e,hf'⟩ := mem_filter.mp hf
      have hi : Moves G univ G univ e.toEquiv :=
        ⟨fun _ => by simp,fun _ _ _ _ => e.map_rel_iff.symm⟩
      refine mem_filter.mpr ⟨mem_univ _,⟨(hΓ _).mp hf,?_⟩,by simp⟩
      intro i hi'
      rw [← hf' _ (occ_sub hi')]
      exact hi.color hc hc (occ_sub hi')
    have hle := card_le_card hh
    conv at hle => rhs; rw [Finset.card_filter]
    exact hle
  obtain ⟨i,hi,j,hj,hij,hi',hj'⟩ := id hm
  have h₁ := occ_mem.mpr ⟨hi,hi'⟩
  have h₂ := occ_mem.mpr ⟨hj,hj'⟩
  rw [show M = occupied C r from hc.active_eq]
  refine ⟨Finset.one_lt_card.mpr ⟨i,h₁,j,h₂,hij⟩,?_,?_⟩
  · obtain ⟨_,f,hf,_⟩ := h.single hc hd he hno h₁
    rw [hcΓ,two_mul]
    have hh := h.exponential hc hd he hno
    rw [← coreCount_same hf.1] at hh
    exact (Nat.mul_le_mul_left _ hcΔ).trans hh
  intro x hx
  obtain ⟨y,f,hf,hy⟩ := h.single hc hd he hno hx
  obtain ⟨g,hg,hg'⟩ := hf.site hy (occ_mem.mp hx).2 (h.lowers hc hd)
    (h.symm.lowers hd hc) hm hn
  exact ⟨y,mem_sdiff.mpr ⟨hf.2.2.1,fun h' => (occ_mem.mp h').2 hy⟩,
    ⟨g,(hΓ _).mpr hg,hg'⟩,fun _ ha ht => hf.sets hy hx h hc hd (size_eq he) ha ht,
    fun _ h' => hf.obstruct hy hno ((hΓ _).mp h')⟩

end

section

open Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

section

/-- Count the connected subsets of the core containing all occupied sites
by the number of omitted vertices. It suffices that some occupied site can
be moved to any bare site of its orbit preserving these counts while the
other occupied sites stay fixed. For two sites the counts in particular
determine their distance. -/
theorem connected_sets_reconstruction (hn : 5 ≤ Fintype.card V) (hg : G.Connected)
    (hd : SameDeck G H) (hc : ∀ i ∈ C, 2 ≤ (C.filter (G.Adj i)).card)
    (hmax : ∀ B : Finset V, (∀ i ∈ B, 2 ≤ (B.filter (G.Adj i)).card) → B ⊆ C)
    (hs : let M := C.filter fun x => ∃ v ∉ C, G.Adj x v
          let Γ := Finset.univ.filter fun f : V ≃ V => (∀ i, i ∈ C ↔ f i ∈ C) ∧
            ∀ i ∈ C, ∀ j ∈ C, G.Adj i j ↔ G.Adj (f i) (f j)
          let L := fun N n => ((C.powersetCard n).filter fun A =>
            N ⊆ C \ A ∧ (G.induce (↑(C \ A) : Set V)).Connected).card
          2 ≤ M.card ∧ ∃ x ∈ M, ∀ y ∈ C \ M, (∃ f ∈ Γ, f x = y) →
            (∀ n, 0 < n → n < C.card → L M n = L (insert y (M.erase x)) n) →
            ∃ f ∈ Γ, f x = y ∧ ∀ i ∈ M, i ≠ x → f i = i) : Nonempty (G ≃g H) := by
  obtain ⟨σ₀,hσ₀⟩ := id hd
  have hh : H.Connected := conn_of_conn (by omega) σ₀.symm
    (fun i => by
      obtain ⟨e⟩ := hσ₀ (σ₀.symm i)
      rw [σ₀.apply_symm_apply] at e
      exact ⟨e.symm⟩) hg
  obtain ⟨hM,x,hx,hh'⟩ := hs
  by_contra hno
  have hl : ∃ v, (G.neighborSet v).ncard = 1 := by
    by_contra! h
    have h₁ : Thick G univ := by
      intro i _
      rw [nbr_all]
      by_cases he : (G.neighborSet i).ncard = 0
      · exfalso
        apply hno
        refine PartialTwoTree.theory_degree_forced_iso G H σ₀ hσ₀
          (deg_eq (by omega) σ₀ hσ₀) ⟨i,?_⟩
        intro j hj
        have ht := (Set.ncard_pos (Set.toFinite (G.neighborSet i))).mpr ⟨j,hj⟩
        omega
      have := h i
      omega
    obtain ⟨i,hi,_⟩ := (mem_filter.mp hx).2
    exact hi (hmax _ h₁ (mem_univ _))
  obtain ⟨A,D,p,q,r,s,g,k,he,_⟩ := residual hn hd hg hh hl hno
  have hAC : A = C := Finset.Subset.antisymm (hmax _ g.thick) (g.maximal hc (subset_univ _))
  subst A
  obtain ⟨_,hd'⟩ := match_deck (by omega) hd
  have aux (B : Finset V) (t : V → T) (hh : 2 ≤ (occupied B t).card) : Many B t := by
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hh
    exact ⟨i,occ_sub hi,j,occ_sub hj,hij,(occ_mem.mp hi).2,(occ_mem.mp hj).2⟩
  have hm : 2 ≤ (occupied C r).card := g.active_eq ▸ hM
  obtain ⟨y,hy,h₁,h₂,h₃⟩ := (g.span_bound hd' k he (aux _ _ hm)
    (aux _ _ (by rwa [← occ_eq he])) (fun ha => hno (ha.iso g k))).2.2 x hx
  obtain ⟨f,hf,hfx,hfix⟩ := hh' _ hy h₁ h₂
  obtain ⟨i,hi,hi',hfi⟩ := h₃ _ hf hfx
  exact hfi (hfix _ hi hi')

end

end

end LeafRec
end

open OMA.S_mse_23945_c2
open scoped Classical
open Finset LeafRec

/-- One leaf. Deleting its support leaves a connected remainder apart
from the isolated leaf, with at least two independent cycles. For support degree
three, removing its closed neighborhood leaves at most two components.
When the leaf card is two-connected, the support and its two remaining
neighbors form a triangle of degree-three vertices with connected exterior.
Removal
of any vertex of the remainder leaves a component larger than one third. The two possible
supports have isomorphic deletions. Each witnessing permutation has another
cycle on which adjacency to the support fails to repeat after two steps.
For every separation outside the closed neighborhood there is an automorphism
of this neighborhood that fixes the leaf and support and cannot be extended
over the chosen side. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
  ∀ G H : SimpleGraph V, ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
    G.Connected → H.Connected →
    let E := G.Adj
    let d := fun i => (G.neighborSet i).ncard
    (∀v, ∃u w, E v u ∧ w≠v ∧ ¬ E v w ∧ d w + 1 = d u) →
    ∀u x y, (∀i, E u i ↔ i = x) → x≠y → y≠u →
    (∀v, (∀i, E v i → d i = 2) →
      ∃i, E v i ∧ ∀j, E i j → j≠v → ¬ E v j → 2 ≤ d j → d j = d x) →
    (∀i≠u, 2 ≤ ((univ.erase u).filter (E i)).card) →
    let S := (univ.erase u).erase x
    (G.induce (↑S : Set V)).Connected →
    (∀z∈S, ∃D⊆S.erase z, (G.induce (↑D : Set V)).Connected ∧ S.card ≤ 3 * D.card) →
    (d x = 3 → Nat.card (G.induce {i | i≠x ∧ ¬ E x i}).ConnectedComponent ≤ 2) →
    (d x = 3 → (∀v≠u, (G.induce {i | i≠u ∧ i≠v}).Connected) →
      (G.induce {i | i≠x ∧ ¬ E x i}).Connected ∧
      ∀a≠u, ∀b≠u, a≠b → E x a → E x b → d a = 3 ∧ E a b) →
    Fintype.card V + d x < G.edgeSet.ncard + 2 →
    (∀D⊆S, (∀i∈D, 2 ≤ (D.filter (E i)).card) →
       (∀B⊆S, (∀i∈B, 2 ≤ (B.filter (E i)).card) → B⊆D) →
       ∀z∈D, (∀i∈D, ∀j∈S \ D, E i j → i = z) →
        (S \ D).card ≤ 2 ∧ ∀i∈S \ D, d i = 2) →
    (let W := insert x (univ.filter (E x))
     let R := fun (S : Finset V) (f : V ≃ V) => (∀i, i∈S ↔ f i∈S) ∧
       ∀i∈S, ∀j∈S, E i j ↔ E (f i) (f j)
     ∀A ⊂ Wᶜ, A.Nonempty → (∀i∈A, ∀j∈Wᶜ, E i j → j∈A) →
       ∃f : V ≃ V, f u = u ∧ f x = x ∧ R W f ∧
         ∀g, R (W ∪ A) g → ∃i∈W, f i≠g i) →
    (∀i≠x, ¬ ∀j, E i j ↔ E x j ∧ j≠u) →
    d y + 1 = d x → 3 * d x < 2 * Fintype.card V + 3 →
    2 * (univ.filter fun i => E x i ∧ E y i).card < d x + 2 →
    (∃e : V ≃ V, (∀i≠u, ∀j≠u, E i j ↔ H.Adj (e i) (e j)) ∧
      (∀i, H.Adj (e u) (e i) ↔ i = y)) →
    (let R := fun f : V ≃ V => f u = u ∧ f x = y ∧
        ∀i≠u, i≠x → ∀j≠u, j≠x → (E i j ↔ E (f i) (f j))
     (∃f, R f) ∧ ∀f, R f → ∃i≠u, (∀n : ℕ, (⇑f)^[n] y≠i) ∧
       ¬ (E x i ↔ E x (f (f i)))) →
    Nonempty (G ≃g H)

/-- Several occupied sites on a core having a vertex of core degree at least
three. Every occupied site can be moved to a bare site, but only by also
moving another occupied site. Each occupied orbit contains a site with
just a single attached leaf. If all orbits have size at most two, there
are exactly two vertices outside the core. The index of the subgroup of core automorphisms
extending to the whole graph is at least two to the number of sites minus one.
Moving an occupied site to its specified bare site preserves the number
of connected induced subsets of each order containing every occupied site. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V, ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      let E := G.Adj
      let d := fun i => (G.neighborSet i).ncard
      (∀ v, ∃ u w : V, E v u ∧ w ≠ v ∧ ¬ E v w ∧
        d w + 1 = d u) →
      (∀ v, (∀ i, E v i → d i = 2) →
        ∃ i, E v i ∧ ∀ j, E i j → j ≠ v → ¬ E v j →
          2 ≤ d j → ∃ a b, E a b ∧
            d a = 1 ∧ d b = d j) →
      ∀ C : Finset V, (∀ i ∈ C, 2 ≤ (C.filter (E i)).card) →
      (∀ B : Finset V, (∀ i ∈ B, 2 ≤ (B.filter (E i)).card) → B ⊆ C) →
      (∃ i ∈ C, 3 ≤ (C.filter (E i)).card) →
      (∃ u ∉ C, ∃ x ∈ C, (∀ i, E u i ↔ i = x) ∧
        (∀ v ∉ C, E x v → v = u)) →
      (∀ B ⊆ C, (∀ i ∈ B, d i = 2) →
        (∑ i ∈ Bᶜ, (B.filter (E i)).card) = 2 →
        ∃ i ∈ Bᶜ, 0 < (B.filter (E i)).card ∧
          ((B.filter (E i)).card ≠ 1 ∨ (∀ j, E j i → d j ≠ 1) ∨
            ∃ a b, E a b ∧ d a = 1 ∧
              d b + 1 = d i)) →
      (let M := C.filter fun x => ∃ v ∉ C, E x v
       let Γ := univ.filter fun f : V ≃ V => (∀ i, i ∈ C ↔ f i ∈ C) ∧
          ∀ i ∈ C, ∀ j ∈ C, E i j ↔ E (f i) (f j)
       let Δ := Γ.filter fun f => ∃ e : G ≃g G, ∀ i ∈ C, e i = f i
       let L := fun N n => ((C.powersetCard n).filter fun A =>
         N ⊆ C \ A ∧ (G.induce (↑(C \ A) : Set V)).Connected).card
       2 ≤ M.card ∧ 2 ^ M.card * Δ.card ≤ 2 * Γ.card ∧
       2 * Fintype.card V ≤ 2 * C.card + M.card * (M.card + 1) ∧
       (Fintype.card V = C.card + 2 ∨
         ∃ i ∈ C, ∃ f ∈ Γ, ∃ e ∈ Γ, f i ≠ i ∧ e i ≠ i ∧ f i ≠ e i) ∧
       (∀ x ∈ M, ∃ f ∈ Γ, ∃ u ∉ C, (∀ i, E u i ↔ i = f x) ∧
          (∀ v ∉ C, E (f x) v → v = u)) ∧
       (∀ x ∈ M, ∃ y ∈ C \ M, (∃ f ∈ Γ, f x = y) ∧
          (∀ n, 0 < n → n < C.card → L M n = L (insert y (M.erase x)) n) ∧
          ∀ f ∈ Γ, f x = y → ∃ i ∈ M, i ≠ x ∧ f i ≠ i)) →
      Nonempty (G ≃g H)

/-- The leaf card is two-connected. The support has degree three.
It suffices to handle a disconnected exterior, a missing edge between
the two remaining neighbors, or a neighbor of degree different from three. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V, ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      let E := G.Adj
      let d := fun i => (G.neighborSet i).ncard
      (∀ v, ∃ u w, E v u ∧ w ≠ v ∧ ¬ E v w ∧ d w + 1 = d u) →
      ∀ u x, (∀ i, E u i ↔ i = x) → (∀ i ≠ u, 2 ≤ d i) → d x = 3 →
      (∀ v ≠ u, (G.induce {i | i ≠ u ∧ i ≠ v}).Connected) →
      ¬ ((G.induce {i | i ≠ x ∧ ¬ E x i}).Connected ∧
        ∀ a ≠ u, ∀ b ≠ u, a ≠ b → E x a → E x b → d a = 3 ∧ E a b) →
      Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → OMA.R_mse_23945_c2_R1.H1 := by
  intro hsingle hmany hpair V _ hV G H hG hH hd hg hh hforced hleaf
  by_contra hno
  obtain ⟨C,D,p,q,r,s,g,k,he,hex,_,hv,hs⟩ := residual hV hd hg hh hleaf hno
  obtain ⟨σ,h⟩ := match_deck (by omega) hd
  have hn := h.no_good hno
  have hbig : ∃ i ∈ C, 3 ≤ (C.filter (G.Adj i)).card := by
    by_contra! h₀
    apply hno
    apply h.round g k (g.round hg ?_) hh he hv
    intro i hi
    have h₁ := g.thick _ hi
    have h₂ : (nbr G C i).card < 3 := h₀ _ hi
    omega
  rcases hs with ⟨x,_,hx,_,ht,_⟩|⟨hm,hm'⟩
  · obtain ⟨u,hCu,hu⟩ := g.single_core hx ht
    have hth : Thick G (univ.erase u) := hCu ▸ g.thick
    have hs₁ : (G.induce {i | i ≠ u ∧ i ≠ x}).Connected :=
      Classical.byContradiction fun hn' => hno
        (h.support_cut (by omega) hg hu.deg hu.edge (min_of_thick hth) hn')
    obtain ⟨K,τ,⟨e⟩,h',hτ,ha⟩ := h.normalize u
    have hne : ¬ Nonempty (G ≃g K) := fun ⟨j⟩ => hno ⟨j.trans e⟩
    obtain ⟨y,hy⟩ := exists_parent (G := K) (u := u)
      (by rw [← hτ,← h'.1]; exact hu.deg)
    have hxy : x ≠ y := by
      intro hxy
      subst y
      exact hne (by rw [ha.same_leaf hu hy]; exact ⟨SimpleGraph.Iso.refl⟩)
    have hs₂ (ht : (G.neighborSet x).ncard = 3) :
        Nat.card (G.induce {i | i ≠ x ∧ ¬ G.Adj x i}).ConnectedComponent ≤ 2 :=
      le_of_not_gt fun hc => hno (separated_reconstruction hV hd hu.deg hu.edge
        (min_of_thick hth) ht hc)
    have heq : (G.neighborSet y).ncard + 1 = (G.neighborSet x).ncard := by
      rw [← degree_stripped hu y,← degree_stripped hu x,if_neg (Ne.symm hxy),
        if_pos rfl,parent_degree ha hu hy h']
    obtain ⟨hl,hl'⟩ := h'.far_rival ha hτ hu hy hxy hG (min_of_thick hth) hne hV
    have hnear (v) (hv : ∀ i, G.Adj v i → (G.neighborSet i).ncard = 2) :
        ∃ i, G.Adj v i ∧ ∀ j, G.Adj i j → j ≠ v → ¬ G.Adj v j →
          2 ≤ (G.neighborSet j).ncard → (G.neighborSet j).ncard = (G.neighborSet x).ncard := by
      obtain ⟨i,hi,hi'⟩ := hn v hv
      refine ⟨i,hi,?_⟩
      intro j hj hj' hj'' hj₂
      obtain ⟨a,b,hab,ha,hb⟩ := hi' j hj hj' hj'' hj₂
      have hau : a = u := Classical.byContradiction (fun h => by
        have := min_of_thick hth a h
        omega)
      subst a
      rw [(hu _).mp hab] at hb
      exact hb.symm
    have hbal (z) (hz : z ∈ (univ.erase u).erase x) :
        ∃ D ⊆ ((univ.erase u).erase x).erase z, (G.induce (↑D : Set V)).Connected ∧
          ((univ.erase u).erase x).card ≤ 3 * D.card := by
      by_contra! hn'
      apply hno (balanced_cut_reconstruction hV hg hd hu.deg hu.edge (min_of_thick hth)
        (z := z) ⟨(mem_erase.mp (mem_erase.mp hz).2).1,(mem_erase.mp hz).1⟩ ?_)
      intro S D hd' hc'
      have hh := hn' D hd' hc'
      have he : S.card + 1 = ((univ.erase u).erase x).card := card_erase_add_one hz
      omega
    have hs₁' := hs₁
    rw [outside_connected] at hs₁'
    apply hno
    refine hsingle V hV G H hG hH hd hg hh hforced u x y hu hxy (Ne.symm hy.ne) hnear
      (fun i hi => hth i (mem_erase.mpr ⟨hi,mem_univ _⟩)) hs₁' hbal hs₂
      (fun ht hc => Classical.byContradiction fun hn' =>
        hno (hpair V hV G H hG hH hd hg hh hforced u x hu (min_of_thick hth) ht hc hn'))
      (h.support_surplus hG hH hu hth hs₁ hno) (h.narrow hV hu hth hs₁ hno)
      (h.boundary hu (min_of_thick hth) hno)
      (fun _ hi ht => hno (twin_support_reconstruction (by omega) hd hu.deg hu.edge
        (min_of_thick hth) hi ht)) heq hl' hl ?_ ?_
    · refine ⟨e.toEquiv,fun i hi j hj =>
        (ha i (mem_univ _) hi j (mem_univ _) hj).trans e.map_rel_iff.symm,
        fun i => e.map_rel_iff.trans (hy i)⟩
    constructor
    · obtain ⟨_,f,hfx,hfu,hf⟩ := agreement_parent h' ha hu hy hth
      exact ⟨f,hfu,hfx,fun i hi hix j hj hjx =>
        hf.adj _ (mem_erase.mpr ⟨hix,mem_erase.mpr ⟨hi,mem_univ _⟩⟩)
          _ (mem_erase.mpr ⟨hjx,mem_erase.mpr ⟨hj,mem_univ _⟩⟩)⟩
    rintro f ⟨hfu,hfx,hf⟩
    by_contra! hp
    have hm : Moves G ((univ.erase u).erase x) G ((univ.erase u).erase y) f := by
      constructor
      · intro i
        have h₁ : f i = u ↔ i = u := by
          conv => lhs; rhs; rw [← hfu]
          exact f.injective.eq_iff
        simp only [mem_erase,mem_univ,ne_eq,← hfx,f.injective.eq_iff,h₁]
      intro i hi j hj
      exact hf _ (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
        _ (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1
    have heven : EvenLinks G (univ.erase u) f x y :=
      fun i hi h => hp i (mem_erase.mp hi).1 h
    obtain ⟨a,ha₁,hax⟩ := hm.reflect (mem_erase.mpr ⟨Ne.symm hu.ne,mem_univ _⟩)
      (mem_erase.mpr ⟨Ne.symm hy.ne,mem_univ _⟩) hfx heven
    exact hne (ha.iso hu hy (unmark ha₁) hax ha₁)
  have hc := g.span_bound h k he hm hm' (fun ha => hno (ha.iso g k))
  exact hno (hmany V hV G H hG hH hd hg hh hforced hn C g.thick
    (fun _ ht => g.maximal ht (subset_univ _)) hbig (g.short hv)
    (h.no_connector hg hh g k (size_eq he) hno)
    ⟨hc.1,hc.2.1,Crown.population h g k hex hm hm',
      h.orbits g k he hex hm hm' (fun ha => hno (ha.iso g k)),g.levels k h hex hm hm',hc.2.2⟩)

theorem exact_equivalence : (H1 ∧ H2 ∧ H3) ↔ OMA.R_mse_23945_c2_R1.H1 := by
  refine ⟨fun h => main h.1 h.2.1 h.2.2,fun h => ⟨?_,?_,?_⟩⟩
  · intro V _ hV G H hG hH hd hg hh _ _ he u x _ hu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact h V hV G H hG hH hd hg hh he ⟨u,(show LeafAt G u x from hu).deg⟩
  · intro V _ hV G H hG hH hd hg hh _ _ he _ C _ _ _ hs _ _
    obtain ⟨u,_,x,_,hu,_⟩ := hs
    exact h V hV G H hG hH hd hg hh he ⟨u,(show LeafAt G u x from hu).deg⟩
  intro V _ hV G H hG hH hd hg hh _ _ he u x hu _ _ _ _
  exact h V hV G H hG hH hd hg hh he ⟨u,(show LeafAt G u x from hu).deg⟩

end OMA.R_mse_23945_c2_R1_H1_R1

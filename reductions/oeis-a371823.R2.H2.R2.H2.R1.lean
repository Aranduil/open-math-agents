import OMAReductions.R_oeis_a371823_R2_H2_R2

-- Reduction oeis-a371823.R2.H2.R2.H2.R1 of step oeis-a371823.R2.H2.R2.H2
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# Cut ranks after deleting the largest entry

Sources: https://oeis.org/A371822 and https://oeis.org/A371823 (T. Scheuerle).
The two-placement inequality and peak_erase, unpeak and get_iff are due to
@qtyan0721 in https://github.com/lefttosolve2/open-math-agents/pull/390177 .
We also use row_perm from #373851. For a different rank relation see #385019.
The root statement is by @journeyseeker29-dotcom. See also @bdharris26's
#205871. As in #373851 we use the textual tie rule formalized upstream.
For the discrepancy with the printed third row of A371822 see issue
#228737 and root desk notes #579278 (@blakestone-x) and #2353197
(@ckpxgfnksd-max). We do not assert equivalence of the two recursions.
The getD argument below adapts the peak lemmas from #390177 in the other direction.

For a sublist of the shortened permutation, record its type t and the
numbers i,j of selected positions to the left of the old and proposed gaps.
A key (t,i) is blocked if t can be obtained by deleting the largest entry of
some sublist of the short word at rank i, counted from zero.
E keeps all j for each unblocked key. K projects E to those keys.
J projects ALL triples to (t,j), including those with a blocked source.
In particular, a hit in K intersect J need not use a single occurrence.

C relaxes this hit by filling the gaps between the least and greatest
j for each t. L records loops, Q records branching keys in E, and
R consists of branching hits in C without a loop. The two exact costs
of the relaxation are given by correction. The shorter mask space in
collision_budget includes blocked sources and counts a type only once
in D, even if it appears with several different old ranks in U.
I keeps keys that also fit the new side lengths. In H we additionally
require a live key and a more extreme old rank of that same type.
Thus L union H bounds C without having to compute any new-rank
interval. Only cuts where this bound exceeds the budget need tests.

The deck identities and boundary cases apply to arbitrary permutations.
The remaining tests H1 and H2 on the specified rows are open.
-/

namespace OMA.R_oeis_a371823_R2_H2_R2_H2_R1
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2 OMA.R_oeis_a371823_R2_H2_R2 Finset
open scoped Classical

private theorem reading (a b : List ℕ) (x k : ℕ) :
    (a ++ x :: b).getD k 0 =
      if k = a.length then x else (a ++ b).getD (if k < a.length then k else k-1) 0 := by
  split
  · subst k
    simp
  · split
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega),
        show k-a.length = (k-1-a.length)+1 by omega, List.getD_cons_succ]

private theorem with_peak {a b : List ℕ} {x : ℕ} (low : ∀ z ∈ a++b, z < x)
    (i j : ℕ) (hi : i < (a++x::b).length) (hj : j < (a++x::b).length) :
    ((a++x::b).getD i 0 < (a++x::b).getD j 0) ↔
      i ≠ a.length ∧ (j = a.length ∨
        (a++b).getD (if i < a.length then i else i-1) 0 <
        (a++b).getD (if j < a.length then j else j-1) 0) := by
  have bound (k : ℕ) (hk : k < (a++x::b).length) (h : k ≠ a.length) :
      (a++b).getD (if k < a.length then k else k-1) 0 < x := by
    have h' : (if k < a.length then k else k-1) < (a++b).length := by
      simp only [List.length_append, List.length_cons] at hk ⊢
      split <;> omega
    rw [List.getD_eq_getElem _ _ h']
    exact low _ (List.getElem_mem h')
  rw [reading, reading]
  by_cases ei : i = a.length
  · by_cases ej : j = a.length
    · simp [ei, ej]
    · simp [ei, ej]
      exact (bound j hj ej).le
  · by_cases ej : j = a.length
    · simp [ei, ej]
      exact bound i hi ei
    · simp [ei, ej]

/-- The deleted type and the old rank completely determine a peak extension. -/
theorem peak_key {F : List ℕ → List ℕ} (hf : ∀ u v, F u = F v ↔ SamePattern u v)
    {a b c d : List ℕ} {x y : ℕ}
    (lo : ∀ z ∈ a++b, z < x) (lo' : ∀ z ∈ c++d, z < y) :
    F (a++x::b) = F (c++y::d) ↔ (F (a++b), a.length) = (F (c++d), c.length) := by
  rw [hf, Prod.mk.injEq, hf]
  refine ⟨peak_erase lo lo', ?_⟩
  rintro ⟨h, e⟩
  obtain ⟨len,hcmp⟩ := get_iff.mp h
  have sz : (a++x::b).length = (c++y::d).length := by
    simp only [List.length_append, List.length_cons] at len ⊢
    omega
  apply get_iff.mpr
  refine ⟨sz, ?_⟩
  intro i j hi hj
  rw [with_peak lo i j hi hj, with_peak lo' i j (sz ▸ hi) (sz ▸ hj), ← e]
  by_cases ci : i = a.length
  · simp [ci]
  by_cases cj : j = a.length
  · simp [cj]
  have valid (k : ℕ) (hk : k < (a++x::b).length) (hn : k ≠ a.length) :
      (if k < a.length then k else k-1) < (a++b).length := by
    simp only [List.length_append, List.length_cons] at hk ⊢
    split <;> omega
  rw [hcmp _ _ (valid i hi ci) (valid j hj cj)]

/-- Test whether a key is already represented, without inserting a new peak. -/
theorem blocked_iff {F : List ℕ → List ℕ} (hf : ∀ u v, F u = F v ↔ SamePattern u v)
    {a b s : List ℕ} {m : ℕ} (lo : ∀ z ∈ a++b, z < m) :
    F (a++m::b) ∈ s.sublists.toFinset.image F ↔
      ∃ u v x, (u++x::v).Sublist s ∧ (∀ y ∈ u++v, y < x) ∧
        (F (u++v),u.length) = (F (a++b),a.length) := by
  constructor
  · intro h
    obtain ⟨w,hw,ew⟩ := mem_image.mp h
    obtain ⟨u,v,x,rfl,_,hx,_⟩ := unpeak lo ((hf _ _).mp ew.symm)
    exact ⟨u,v,x,List.mem_sublists.mp (List.mem_toFinset.mp hw),hx,
      (peak_key hf hx lo).mp ew⟩
  · rintro ⟨u,v,x,h,hx,e⟩
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_sublists.mpr h),
      (peak_key hf hx lo).mpr e⟩

theorem split_count {a b u v : List ℕ} (hd : (a++b).Nodup)
    (hu : u.Sublist a) (hv : v.Sublist b) :
    ((u++v).filter (fun x => decide (x ∈ a))).length = u.length := by
  have yes : u.filter (fun x => decide (x ∈ a)) = u :=
    List.filter_eq_self.mpr fun _ hx => decide_eq_true (hu.subset hx)
  have no : v.filter (fun x => decide (x ∈ a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx eq
    exact (List.nodup_append.mp hd).2.2 x (of_decide_eq_true eq) x (hv.subset hx) rfl
  rw [List.filter_append,yes,no,List.append_nil]

theorem image_size {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ}
    (same : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    (s.image f).card = (s.image g).card := by
  have le {δ ε : Type} [DecidableEq δ] [DecidableEq ε]
      (u : α → δ) (v : α → ε) (h : ∀ a ∈ s, ∀ b ∈ s, v a = v b → u a = u b) :
      (s.image u).card ≤ (s.image v).card := by
    by_cases hs : s.Nonempty
    case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hs]
    obtain ⟨a0, _⟩ := hs
    have rep : ∀ y ∈ s.image u, ∃ x ∈ s, u x = y := fun _ hy => mem_image.mp hy
    choose t ht et using rep
    let lift : δ → ε := fun y => if hy : y ∈ s.image u then v (t y hy) else
      v a0
    exact card_le_card_of_injOn lift (by
      intro y hy
      have h' : y ∈ s.image u := hy
      change lift y ∈ s.image v
      dsimp only [lift]
      rw [dif_pos h']
      exact mem_image_of_mem v (ht y h')) (by
      intro y hy z hz he
      have hy' : y ∈ s.image u := hy
      have hz' : z ∈ s.image u := hz
      dsimp only [lift] at he
      rw [dif_pos hy',dif_pos hz'] at he
      exact (et y hy').symm.trans ((h _ (ht y hy') _ (ht z hz') he).trans (et z hz')))
  exact Nat.le_antisymm (le f g fun a ha b hb => (same a ha b hb).mpr)
    (le g f fun a ha b hb => (same a ha b hb).mp)


/-- Choosing at a cut, before or after inserting a maximum. -/
theorem old_or_peak {s a b : List ℕ} {x : ℕ} (h : s.Sublist (a++x::b)) :
    s.Sublist (a++b) ∨ ∃ u v, u.Sublist a ∧ v.Sublist b ∧ s = u++x::v := by
  obtain ⟨u,w,rfl,hu,hw⟩ := List.sublist_append_iff.mp h
  rcases List.sublist_cons_iff.mp hw with hb|⟨v,rfl,hv⟩
  · exact Or.inl (hu.append hb)
  · exact Or.inr ⟨u,v,hu,hv,rfl⟩

theorem split_pair {u v : List ℕ} {p : List ℕ × List ℕ} :
    p ∈ u.sublists.toFinset ×ˢ v.sublists.toFinset ↔ p.1.Sublist u ∧ p.2.Sublist v := by
  rw [mem_product,List.mem_toFinset,List.mem_toFinset,List.mem_sublists,List.mem_sublists]

theorem in_deck {s u : List ℕ} (F : List ℕ → List ℕ) (h : u.Sublist s) :
    F u ∈ s.sublists.toFinset.image F := by
  exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_sublists.mpr h),rfl⟩

/-- Each fresh key has a mark. A key with two distinct marks contributes
at least one additional unit, regardless of gaps between the marks. -/
theorem two_marks {α : Type} [DecidableEq α] (E : Finset (α × ℕ)) :
    let K := E.image Prod.fst
    let Q := K.filter fun k => ∃ i j, (k,i) ∈ E ∧ (k,j) ∈ E ∧ i ≠ j
    K.card + Q.card ≤ E.card := by
  intro K Q
  have fibres := card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := K)
    (fun _ h => mem_image_of_mem Prod.fst h)
  rw [fibres]
  have q : Q.card = ∑ k ∈ K, if (∃ i j, (k,i) ∈ E ∧ (k,j) ∈ E ∧ i ≠ j) then 1 else 0 := by
    rw [← sum_filter]
    simp [Q]
  have total : K.card = ∑ _ ∈ K, (1 : ℕ) := by simp
  rw [total]
  rw [q, ← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  split
  · rename_i h
    obtain ⟨i,j,hi,hj,ne⟩ := h
    apply one_lt_card.mpr
    exact ⟨(k,i),mem_filter.mpr ⟨hi,rfl⟩,(k,j),mem_filter.mpr ⟨hj,rfl⟩,
      fun e => ne (congrArg Prod.snd e)⟩
  · obtain ⟨p,hp,ep⟩ := mem_image.mp hk
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,ep⟩⟩

/-- Two masks at the old cut give the same key exactly when their
peak extensions have the same type. Recover the number chosen before
the proposed cut by filtering the mask. -/
theorem marked_model {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {A B a b : List ℕ} {m : ℕ} (roweq : A++m::B = a++b)
    (nd : (a++b).Nodup) (low : ∀ x ∈ A++B, x < m) :
    let l := a.filter (· < m)
    let r := b.filter (· < m)
    let X := (l++r).sublists.toFinset.image F
    let Y := (a++b).sublists.toFinset.image F
    let Z := (l++(m+1)::r).sublists.toFinset.image F
    let S := a.sublists.toFinset ×ˢ b.sublists.toFinset
    let W := (S.filter fun p => F (p.1++p.2) ∉ X).image fun p => (F (p.1++p.2), p.1.length)
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J := T.image fun z => (z.1.1,z.2)
    (Y \ X).card = K.card ∧ W.card = E.card ∧
      (Y ∩ Z).card = X.card + (K ∩ J).card := by
  intro l r X Y Z S W P T E K J
  have allA : A.filter (· < m) = A :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (low x (List.mem_append_left _ hx))
  have allB : B.filter (· < m) = B :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (low x (List.mem_append_right _ hx))
  have cut : A++B = l++r := by
    dsimp only [l,r]
    rw [← List.filter_append,← roweq,List.filter_append,allA,List.filter_cons]
    simp [allB]
  have short : (l++r).Nodup := by
    dsimp only [l,r]
    rw [← List.filter_append]
    exact nd.filter _
  let key := fun p : List ℕ × List ℕ => (F (p.1++p.2), p.1.length)
  let full := fun p : List ℕ × List ℕ => p.1++m::p.2
  let f := fun p => F (full p)
  let mark := fun p : List ℕ × List ℕ => ((p.1++p.2).filter (fun x => decide (x ∈ l))).length
  let code := fun p => (key p,mark p)
  let live := P.filter fun p => f p ∉ X
  have sub {p} (hp : p ∈ P) : (p.1++p.2).Sublist (A++B) :=
    (split_pair.mp hp).1.append (split_pair.mp hp).2
  have lo {p} (hp : p ∈ P) : ∀ x ∈ p.1++p.2, x < m := fun x hx => low x ((sub hp).subset hx)
  have subfull {p} (hp : p ∈ P) : (full p).Sublist (a++b) := by
    rw [← roweq]
    exact (split_pair.mp hp).1.append ((split_pair.mp hp).2.cons_cons m)
  have eq {p q} (hp : p ∈ P) (hq : q ∈ P) : f p = f q ↔ key p = key q :=
    peak_key hf (lo hp) (lo hq)
  have te : E = live.image code := by
    ext z
    dsimp only [E,T,live]
    rw [mem_filter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,h⟩
      refine ⟨p,mem_filter.mpr ⟨hp,?_⟩,rfl⟩
      change F (p.1++m::p.2) ∉ (l++r).sublists.toFinset.image F
      rw [← cut,blocked_iff hf (lo hp)]
      exact h
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      refine ⟨⟨p,h,rfl⟩,?_⟩
      change F (p.1++m::p.2) ∉ (l++r).sublists.toFinset.image F at h'
      rw [← cut,blocked_iff hf (lo h)] at h'
      exact h'
  have keys : K = live.image key := by rw [show K = E.image Prod.fst from rfl,te,image_image]; rfl
  have rep {y} (hy : y ∈ Y \ X) : ∃ p ∈ live, f p = y := by
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    have h := List.mem_sublists.mp (List.mem_toFinset.mp hs)
    change s.Sublist (a++b) at h
    rw [← roweq] at h
    rcases old_or_peak h with h' | ⟨u,v,hu,hv,rfl⟩
    · rw [cut] at h'
      exact (hx (in_deck F h')).elim
    · exact ⟨(u,v),mem_filter.mpr ⟨split_pair.mpr ⟨hu,hv⟩,hx⟩,rfl⟩
  have yin {p} (hp : p ∈ live) : f p ∈ Y \ X :=
    mem_sdiff.mpr ⟨in_deck F (subfull (mem_filter.mp hp).1),(mem_filter.mp hp).2⟩
  have ycode : Y \ X = live.image f := by
    ext y
    rw [mem_image]
    exact ⟨rep,by rintro ⟨p,hp,rfl⟩; exact yin hp⟩
  have ky : (Y \ X).card = K.card := by
    rw [keys,ycode]
    exact image_size fun _ hp _ hq => eq (mem_filter.mp hp).1 (mem_filter.mp hq).1


  let extension := fun p => (f p, mark p + (if m ∈ a then 1 else 0))
  have shift {p} (hp : p ∈ P) :
      ((full p).filter (fun x => decide (x ∈ a))).length =
        mark p + (if m ∈ a then 1 else 0) := by
    have memb (z : ℕ) (hz : z ∈ p.1++p.2) : z ∈ l ↔ z ∈ a := by
      simp [l,lo hp z hz]
    have hh : (p.1++p.2).filter (fun x => decide (x ∈ l)) =
              (p.1++p.2).filter (fun x => decide (x ∈ a)) := by
      apply List.filter_congr
      intro z hz
      simp [memb z hz]
    dsimp only [full,mark]
    rw [hh,List.filter_append,List.filter_append,List.filter_cons]
    by_cases hm : m ∈ a <;> simp [hm]
    omega
  have wcode : W = live.image extension := by
    ext w
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,h0,rfl⟩ := mem_image.mp h
      obtain ⟨hs,hnot⟩ := mem_filter.mp h0
      have hu : u.Sublist a := (split_pair.mp hs).1
      have hv : v.Sublist b := (split_pair.mp hs).2
      have subuv := hu.append hv
      rw [← roweq] at subuv
      rcases old_or_peak subuv with h'|⟨c,d,hc,hd,e⟩
      · rw [cut] at h'
        exact (hnot (in_deck F h')).elim
      let t := (c,d)
      have ht : t ∈ P := split_pair.mpr ⟨hc,hd⟩
      have ev : u++v = full t := e
      have nf : f t ∉ X := by change F (full t) ∉ X; rwa [← ev]
      refine mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,nf⟩,?_⟩
      change (F (full t),_) = (F (u++v),u.length)
      rw [← shift ht,← ev,split_count nd hu hv]
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨h,nf⟩ := mem_filter.mp hp
      obtain ⟨u,v,e,hu,hv⟩ := List.sublist_append_iff.mp (subfull h)
      refine mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨split_pair.mpr ⟨hu,hv⟩,?_⟩,?_⟩
      · change F (u++v) ∉ X
        rwa [← e]
      · change (F (u++v),u.length) = (F (full p), _)
        rw [← shift h,e,split_count nd hu hv]
  have kw : W.card = E.card := by
    rw [wcode,te]
    apply image_size
    intro p hp q hq
    simp only [extension, code, Prod.mk.injEq, Nat.add_right_cancel_iff,
      eq (mem_filter.mp hp).1 (mem_filter.mp hq).1]
  have model : J = (l.sublists.toFinset ×ˢ r.sublists.toFinset).image key := by
    ext t
    dsimp only [J,T]
    rw [image_image,mem_image,mem_image]
    constructor
    · rintro ⟨p,hp,rfl⟩
      have h := sub hp
      rw [cut] at h
      obtain ⟨u,v,e,hu,hv⟩ := List.sublist_append_iff.mp h
      refine ⟨(u,v),split_pair.mpr ⟨hu,hv⟩,?_⟩
      change (F (u++v),u.length) = (F (p.1++p.2),mark p)
      dsimp only [mark]
      rw [e,split_count short hu hv]
    · rintro ⟨⟨u,v⟩,h,rfl⟩
      have hu : u.Sublist l := (split_pair.mp h).1
      have hv : v.Sublist r := (split_pair.mp h).2
      have h' := hu.append hv
      rw [← cut] at h'
      obtain ⟨c,d,e,hc,hd⟩ := List.sublist_append_iff.mp h'
      refine ⟨(c,d),split_pair.mpr ⟨hc,hd⟩,?_⟩
      change (F (c++d),((c++d).filter (fun x => decide (x ∈ l))).length) =
        (F (u++v),u.length)
      rw [← e,split_count short hu hv]
  have lo2 {u v : List ℕ} (hu : u.Sublist l) (hv : v.Sublist r) : ∀ x ∈ u++v, x < m+1 := by
    have h := hu.append hv
    rw [← cut] at h
    exact fun x hx => Nat.lt_succ_of_lt (low x (h.subset hx))
  have hits {p} (hp : p ∈ live) : f p ∈ Z ↔ key p ∈ J := by
    rw [model]
    conv_rhs => rw [mem_image]
    obtain ⟨h,no⟩ := mem_filter.mp hp
    constructor
    · intro hz
      obtain ⟨s,hs,ef⟩ := mem_image.mp hz
      have hsub := List.mem_sublists.mp (List.mem_toFinset.mp hs)
      rcases old_or_peak hsub with h'|⟨u,v,hu,hv,rfl⟩
      · exact (no (ef ▸ in_deck F h')).elim
      · exact ⟨(u,v),split_pair.mpr ⟨hu,hv⟩,(peak_key hf (lo2 hu hv) (lo h)).mp ef⟩
    · rintro ⟨⟨u,v⟩,hs,e⟩
      obtain ⟨hu,hv⟩ := split_pair.mp hs
      have z := in_deck F (hu.append (hv.cons_cons (m+1)))
      have ep : F (u++(m+1)::v) = f p := (peak_key hf (lo2 hu hv) (lo h)).mpr e
      rw [← ep]
      exact z
  have both : X ⊆ Y ∩ Z := subset_inter
    (mono_deck F ((show l.Sublist a from List.filter_sublist).append
      (show r.Sublist b from List.filter_sublist)))
    (mono_deck F ((List.Sublist.refl (l++r)).middle (m+1)))
  let G := live.filter fun p => key p ∈ J
  have kG : K ∩ J = G.image key := by
    rw [keys]
    ext k
    rw [mem_inter,mem_image]
    conv_rhs => rw [mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,h⟩
      exact ⟨p,mem_filter.mpr ⟨hp,h⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨⟨p,h,rfl⟩,h'⟩
  have yG : (Y ∩ Z) \ X = G.image f := by
    ext y
    rw [mem_sdiff,mem_inter]
    conv_rhs => rw [mem_image]
    constructor
    · rintro ⟨⟨hY,hZ⟩,hx⟩
      obtain ⟨p,hp,rfl⟩ := rep (mem_sdiff.mpr ⟨hY,hx⟩)
      exact ⟨p,mem_filter.mpr ⟨hp,(hits hp).mp hZ⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨h,k⟩ := mem_filter.mp hp
      obtain ⟨hY,hx⟩ := mem_sdiff.mp (yin h)
      exact ⟨⟨hY,(hits h).mpr k⟩,hx⟩
  have bij : ((Y ∩ Z) \ X).card = (K ∩ J).card := by
    rw [yG,kG]
    exact image_size fun _ hp _ hq => eq (mem_filter.mp (mem_filter.mp hp).1).1
      (mem_filter.mp (mem_filter.mp hq).1).1
  refine ⟨ky,kw,?_⟩
  rw [← bij, Nat.add_comm,card_sdiff_add_card_eq_card both]

/-- Moving a cut changes all ranks in the same direction by at most its
distance. Equality means the original pieces respect both cuts. -/
theorem local_rank_motion {A B l r s t : List ℕ}
    (hn : (A ++ B).Nodup) (he : A ++ B = l ++ r)
    (hs : s.Sublist A) (ht : t.Sublist B) :
    let j := ((s ++ t).filter (fun x => decide (x ∈ l))).length
    j ≤ s.length + (l.length - A.length) ∧
    s.length ≤ j + (A.length - l.length) ∧
    (j = s.length ↔ s.Sublist l ∧ t.Sublist r) := by
  have nd : (l ++ r).Nodup := he ▸ hn
  dsimp only
  refine ⟨?_, ?_, ?_, fun h => split_count nd h.1 h.2⟩
  all_goals
    rcases List.append_eq_append_iff.mp he with ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
    · obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp ht
      have h := split_count nd (hs.append hu) hv
      rw [List.append_assoc, List.length_append] at h
      have hd := hu.length_le
      simp only [List.length_append, h]
      first
      | omega
      | intro heq
        have hz : u = [] := List.length_eq_zero_iff.mp (by omega)
        subst u
        exact ⟨hs.trans (List.sublist_append_left _ _), hv⟩
    · obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp hs
      have h := split_count nd hu (hv.append ht)
      have hd := hv.length_le
      simp only [List.append_assoc, List.length_append, h]
      first
      | omega
      | intro heq
        have hz : v = [] := List.length_eq_zero_iff.mp (by omega)
        subst v
        rw [List.append_nil]
        exact ⟨hu, ht.trans (List.sublist_append_right _ _)⟩

/-- Exact number of masks with a loop, before projecting onto patterns. -/
theorem local_rank_loop_count {A B l r : List ℕ}
    (hn : (A ++ B).Nodup) (he : A ++ B = l ++ r) :
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    (P.filter (fun u =>
      ((u.1 ++ u.2).filter (fun x => decide (x ∈ l))).length = u.1.length)).card =
        2 ^ ((l ++ r).length - Nat.dist l.length A.length) := by
  have nd : (l ++ r).Nodup := he ▸ hn
  have key (s t : List ℕ) (hs : s.Sublist A) (ht : t.Sublist B) :=
    (local_rank_motion hn he hs ht).2.2
  dsimp only
  rcases List.append_eq_append_iff.mp he with ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
  · have eq :
        ((A.sublists.toFinset ×ˢ (d ++ r).sublists.toFinset).filter (fun u =>
          ((u.1 ++ u.2).filter (fun x => decide (x ∈ A ++ d))).length = u.1.length)) =
          A.sublists.toFinset ×ˢ r.sublists.toFinset := by
      ext ⟨s,t⟩
      simp only [mem_filter, mem_product, List.mem_toFinset, List.mem_sublists]
      constructor
      · rintro ⟨⟨hs,ht⟩,h⟩
        exact ⟨hs, ((key s t hs ht).mp h).2⟩
      · rintro ⟨hs,ht⟩
        have h := ht.trans (List.sublist_append_right d r)
        exact ⟨⟨hs,h⟩, (key s t hs h).mpr ⟨hs.trans (List.sublist_append_left _ _),ht⟩⟩
    rw [eq, card_product, List.toFinset_card_of_nodup (List.nodup_append.mp hn).1.sublists,
      List.toFinset_card_of_nodup (List.nodup_append.mp nd).2.1.sublists,
      List.length_sublists, List.length_sublists, ← pow_add]
    simp only [List.length_append, Nat.dist]
    congr 1
    omega
  · have eq :
        (((l ++ d).sublists.toFinset ×ˢ B.sublists.toFinset).filter (fun u =>
          ((u.1 ++ u.2).filter (fun x => decide (x ∈ l))).length = u.1.length)) =
          l.sublists.toFinset ×ˢ B.sublists.toFinset := by
      ext ⟨s,t⟩
      simp only [mem_filter, mem_product, List.mem_toFinset, List.mem_sublists]
      constructor
      · rintro ⟨⟨hs,ht⟩,h⟩
        exact ⟨((key s t hs ht).mp h).1,ht⟩
      · rintro ⟨hs,ht⟩
        have h := hs.trans (List.sublist_append_left l d)
        exact ⟨⟨h,ht⟩, (key s t h ht).mpr ⟨hs,ht.trans (List.sublist_append_right _ _)⟩⟩
    rw [eq, card_product, List.toFinset_card_of_nodup (List.nodup_append.mp nd).1.sublists,
      List.toFinset_card_of_nodup (List.nodup_append.mp hn).2.1.sublists,
      List.length_sublists, List.length_sublists, ← pow_add]
    simp only [List.length_append, Nat.dist]
    congr 1
    omega

/-- A branch at distance at most one must have a loop at the same key. -/
theorem local_rank_adjacent {A B l r : List ℕ}
    (hn : (A ++ B).Nodup) (he : A ++ B = l ++ r)
    (hd : Nat.dist l.length A.length ≤ 1) :
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let j := fun u : List ℕ × List ℕ =>
      ((u.1 ++ u.2).filter (fun x => decide (x ∈ l))).length
    ∀ u ∈ P, ∀ v ∈ P, u.1.length = v.1.length → j u ≠ j v →
      j u = u.1.length ∨ j v = v.1.length := by
  intro P j u hu v hv hlen hne
  simp only [P, mem_product, List.mem_toFinset, List.mem_sublists] at hu hv
  obtain ⟨h₁,h₂,_⟩ := local_rank_motion hn he hu.1 hu.2
  obtain ⟨h₃,h₄,_⟩ := local_rank_motion hn he hv.1 hv.2
  unfold Nat.dist at hd
  unfold j at hne ⊢
  omega


/-- Exact accounting for replacing the attainable ranks by their interval
and for counting only the first extra mark per branching key. -/
theorem interval_account (E : Finset ((List ℕ × ℕ) × ℕ)) (J : Finset (List ℕ × ℕ)) :
    let K := E.image Prod.fst
    let Q := K.filter fun k => ∃ i j, (k,i) ∈ E ∧ (k,j) ∈ E ∧ i ≠ j
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    (K ∩ J) ⊆ C ∧ K.card + Q.card ≤ E.card ∧
      2 * (K ∩ J).card + K.card + 2 * (C \ J).card +
        (E.card - (K.card + Q.card)) + Q.card = 2 * C.card + E.card := by
  intro K Q C
  have cq : K.card + Q.card ≤ E.card := two_marks E
  have inc : K ∩ J ⊆ C := by
    rintro ⟨t,i⟩ h
    obtain ⟨hk,hj⟩ := mem_inter.mp h
    exact mem_filter.mpr ⟨hk,⟨i,hj,le_rfl⟩,⟨i,hj,le_rfl⟩⟩
  have eq : C ∩ J = K ∩ J := by
    apply Subset.antisymm
    · intro k hk
      obtain ⟨h,m⟩ := mem_inter.mp hk
      exact mem_inter.mpr ⟨(mem_filter.mp h).1,m⟩
    · exact subset_inter inc inter_subset_right
  refine ⟨inc,cq,?_⟩
  have c := card_sdiff_add_card_eq_card (show C ∩ J ⊆ C from inter_subset_left)
  have t : C \ (C ∩ J) = C \ J := by ext; simp
  rw [t,eq] at c
  omega

/-- An adjacent gap has no branching keys without a loop.
The number of live loop keys never exceeds the exact mask count. -/
theorem loop_budget (F : List ℕ → List ℕ) {A B l r : List ℕ}
    (nd : (A++B).Nodup) (cut : A++B = l++r) :
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J : Finset (List ℕ × ℕ) := T.image fun z => (z.1.1,z.2)
    let L := K.filter fun k => (k,k.2) ∈ E
    let Q := K.filter fun k => ∃ i j, (k,i) ∈ E ∧ (k,j) ∈ E ∧ i ≠ j
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    let R := (C ∩ Q) \ L
    L.card ≤ 2 ^ ((l++r).length - Nat.dist l.length A.length) ∧
    (Nat.dist l.length A.length ≤ 1 → R = ∅) := by
  intro P T E K J L Q C R
  let j := fun p : List ℕ × List ℕ => ((p.1++p.2).filter (fun x => decide (x ∈ l))).length
  let mask := P.filter fun p => j p = p.1.length
  have rep {k : List ℕ × ℕ} {i} (h : (k,i) ∈ E) :
      ∃ p ∈ P, (F (p.1++p.2),p.1.length) = k ∧ j p = i := by
    obtain ⟨p,hp,e⟩ := mem_image.mp (mem_filter.mp h).1
    exact ⟨p,hp,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩
  constructor
  · have sub : L ⊆ mask.image (fun p => (F (p.1++p.2),p.1.length)) := by
      intro k hk
      obtain ⟨p,hp,e,h⟩ := rep (mem_filter.mp hk).2
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h.trans (congrArg Prod.snd e).symm⟩,e⟩
    exact (card_le_card sub).trans (card_image_le.trans (local_rank_loop_count nd cut).le)
  · intro hd
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨h,no⟩ := mem_sdiff.mp hk
    obtain ⟨hK,i,t,hi,ht,ne⟩ := mem_filter.mp (mem_inter.mp h).2
    obtain ⟨p,hp,ep,ej⟩ := rep hi
    obtain ⟨q,hq,eq,et⟩ := rep ht
    have u : p.1.length = k.2 := congrArg Prod.snd ep
    have v : q.1.length = k.2 := congrArg Prod.snd eq
    have diff : j p ≠ j q := by rw [ej,et]; exact ne
    have z : j p = p.1.length ∨ j q = q.1.length :=
      local_rank_adjacent nd cut hd p hp q hq (u.trans v.symm) diff
    apply no
    refine mem_filter.mpr ⟨hK,?_⟩
    rcases z with z|z
    · rwa [← u,← z,ej]
    · rwa [← v,← z,et]

theorem local_rank_block {A B l r s t : List ℕ} {v M : ℕ}
    {F : List ℕ → List ℕ}
    (hf : ∀ x y, F x = F y ↔ OMA.S_oeis_a371823.SamePattern x y)
    (hn : (A ++ B).Nodup) (he : A ++ B = l ++ r)
    (hs : s.Sublist A) (ht : t.Sublist B)
    (hj : ((s ++ t).filter (fun x => decide (x ∈ l))).length = s.length)
    (hv : v ∈ l ∧ v ∈ B ∨ v ∈ A ∧ v ∈ r)
    (hm : v ≤ M) (hl : ∀ x ∈ s ++ t, x < v) :
    F (s ++ M :: t) ∈ (A ++ B).sublists.toFinset.image F := by
  obtain ⟨hs',ht'⟩ := (local_rank_motion hn he hs ht).2.2.mp hj
  have ins {a d b : List ℕ} (ha : s.Sublist a) (hb : t.Sublist b)
      (hd : v ∈ d) : (s ++ v :: t).Sublist (a ++ (d ++ b)) := by
    obtain ⟨w,z,rfl⟩ := List.mem_iff_append.mp hd
    rw [List.append_assoc, List.cons_append]
    exact ha.append (((hb.trans (List.sublist_append_right z b)).cons_cons v).trans
      (List.sublist_append_right w _))
  have hsub : (s ++ v :: t).Sublist (A ++ B) := by
    have nd : (l ++ r).Nodup := he ▸ hn
    rcases List.append_eq_append_iff.mp he with ⟨d,rfl,rfl⟩ | ⟨d,rfl,rfl⟩
    · apply ins hs ht'
      rcases hv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact (List.mem_append.mp h₁).resolve_left fun hvA =>
          (List.nodup_append.mp hn).2.2 _ hvA _ h₂ rfl
      · exact False.elim ((List.nodup_append.mp hn).2.2 _ h₁ _
          (List.mem_append.mpr (Or.inr h₂)) rfl)
    · rw [List.append_assoc]
      apply ins hs' ht
      rcases hv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact False.elim ((List.nodup_append.mp nd).2.2 _ h₁ _
          (List.mem_append.mpr (Or.inr h₂)) rfl)
      · exact (List.mem_append.mp h₁).resolve_left fun hvl =>
          (List.nodup_append.mp nd).2.2 _ hvl _ h₂ rfl
  apply mem_image.mpr
  refine ⟨s ++ v :: t, List.mem_toFinset.mpr (List.mem_sublists.mpr hsub), (hf _ _).mpr ?_⟩
  let f := fun z : ℕ => if z < v then z else z + (M - v)
  have hmono : StrictMono f := by
    intro x y hxy
    dsimp only [f]
    split_ifs <;> omega
  have hfix (u : List ℕ) (hu : ∀ x ∈ u, x < v) : u.map f = u := by
    have e : u.map f = u.map id := List.map_congr_left fun x h => if_pos (hu x h)
    simpa using e
  have hmap : (s ++ v :: t).map f = s ++ M :: t := by
    rw [List.map_append, List.map_cons,
      hfix s (fun x hx => hl x (List.mem_append.mpr (Or.inl hx))),
      hfix t (fun x hx => hl x (List.mem_append.mpr (Or.inr hx)))]
    have e : f v = M := by
      simp only [f, lt_self_iff_false, if_false]
      omega
    rw [e]
  rw [← hmap]
  refine ⟨by simp, ?_⟩
  intro i j hi hj'
  simp only [List.get_eq_getElem, List.getElem_map, hmono.lt_iff_lt]

/-- With the global maximum between cuts, no fresh key has a loop. -/
theorem local_rank_block_max {A B l r s t : List ℕ} {v M : ℕ}
    {F : List ℕ → List ℕ}
    (hf : ∀ x y, F x = F y ↔ OMA.S_oeis_a371823.SamePattern x y)
    (hn : (A ++ B).Nodup) (he : A ++ B = l ++ r)
    (hs : s.Sublist A) (ht : t.Sublist B)
    (hj : ((s ++ t).filter (fun x => decide (x ∈ l))).length = s.length)
    (hv : v ∈ l ∧ v ∈ B ∨ v ∈ A ∧ v ∈ r)
    (hm : v ≤ M) (hl : ∀ x ∈ A ++ B, x ≤ v) :
    F (s ++ M :: t) ∈ (A ++ B).sublists.toFinset.image F := by
  apply local_rank_block hf hn he hs ht hj hv hm
  intro x hx
  apply lt_of_le_of_ne (hl x ((hs.append ht).subset hx))
  rintro rfl
  obtain ⟨hs',ht'⟩ := (local_rank_motion hn he hs ht).2.2.mp hj
  have nd : (l ++ r).Nodup := he ▸ hn
  rcases List.mem_append.mp hx with h | h <;>
    rcases hv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact (List.nodup_append.mp hn).2.2 _ (hs.subset h) _ h₂ rfl
  · exact (List.nodup_append.mp nd).2.2 _ (hs'.subset h) _ h₂ rfl
  · exact (List.nodup_append.mp nd).2.2 _ h₁ _ (ht'.subset h) rfl
  · exact (List.nodup_append.mp hn).2.2 _ h₁ _ (ht.subset h) rfl


/-- The rank at either cut and the number of letters after it
are bounded by the corresponding side lengths. -/
theorem rank_rectangle {A B l r : List ℕ} (hn : (A++B).Nodup)
    (he : A++B = l++r) {p : List ℕ × List ℕ}
    (hp : p ∈ A.sublists.toFinset ×ˢ B.sublists.toFinset) :
    let j := ((p.1++p.2).filter (fun x => decide (x ∈ l))).length
    p.1.length ≤ A.length ∧ p.2.length ≤ B.length ∧
    j ≤ l.length ∧ p.1.length + p.2.length ≤ j + r.length ∧
    j ≤ p.1.length + p.2.length ∧ j ≤ p.1.length + (l.length - A.length) ∧
    p.1.length ≤ j + (A.length - l.length) := by
  obtain ⟨hs,ht⟩ := split_pair.mp hp
  have sub := hs.append ht
  rw [he] at sub
  obtain ⟨u,v,e,hu,hv⟩ := List.sublist_append_iff.mp sub
  have mtn := local_rank_motion hn he hs ht
  refine ⟨hs.length_le,ht.length_le,?_,?_,?_,mtn.1,mtn.2.1⟩
  all_goals
    rw [e, split_count (he ▸ hn) hu hv]
    have len := congrArg List.length e
    rw [List.length_append,List.length_append] at len
    have := hv.length_le
    first | exact hu.length_le | omega

/-- Even an interval hit must fit the shorter left and right sides.
If it has no loop, there are two occurrences with strictly separated
old ranks and strictly separated new ranks, in the same order.
This forces both cuts into the interior. -/
theorem interval_support {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {A B l r : List ℕ} (nd : (A++B).Nodup) (cut : A++B = l++r) :
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J : Finset (List ℕ × ℕ) := T.image fun z => (z.1.1,z.2)
    let L := K.filter fun k => (k,k.2) ∈ E
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    let j := fun p : List ℕ × List ℕ => ((p.1++p.2).filter (fun x => decide (x ∈ l))).length
    ∀ k ∈ C, ∃ p ∈ P, (F (p.1++p.2),p.1.length) = k ∧
      p.1.length ≤ min A.length l.length ∧ p.2.length ≤ min B.length r.length ∧
      (k ∉ L →
        (0 < A.length ∧ 0 < B.length ∧ 0 < l.length ∧ 0 < r.length ∧ A.length ≠ l.length) ∧
        ∃ q ∈ P, F (q.1++q.2) = k.1 ∧
          ((q.1.length < k.2 ∧ j q ≤ k.2 ∧ k.2 < j p) ∨
           (k.2 < q.1.length ∧ j p < k.2 ∧ k.2 ≤ j q))) := by
  intro P T E K J L C j k hc
  obtain ⟨hk,⟨i,hi,lo⟩,h,hh,up⟩ := mem_filter.mp hc
  obtain ⟨⟨k',jp⟩,live,eq⟩ := mem_image.mp hk
  change k' = k at eq
  subst k'
  obtain ⟨mem,ok⟩ := mem_filter.mp live
  obtain ⟨p,hp,ep⟩ := mem_image.mp mem
  have key : (F (p.1++p.2),p.1.length) = k := (Prod.mk.inj ep).1
  have fp : F (p.1++p.2) = k.1 := congrArg Prod.fst key
  have ip : p.1.length = k.2 := congrArg Prod.snd key
  have read {t : ℕ} (ht : (k.1,t) ∈ J) :
      ∃ q ∈ P, F (q.1++q.2) = k.1 ∧ j q = t ∧
        q.1.length + q.2.length = p.1.length + p.2.length := by
    obtain ⟨z,hz,e⟩ := mem_image.mp ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    have f : F (q.1++q.2) = k.1 := (Prod.mk.inj e).1
    have len := ((hf _ _).mp (f.trans fp.symm)).1
    rw [List.length_append,List.length_append] at len
    exact ⟨q,hq,f,(Prod.mk.inj e).2,len⟩
  obtain ⟨x,hx,fx,ex,sx⟩ := read hi
  obtain ⟨y,hy,fy,ey,sy⟩ := read hh
  have bounds {q} (hq : q ∈ P) :
      q.1.length ≤ A.length ∧ q.2.length ≤ B.length ∧ j q ≤ l.length ∧
      q.1.length + q.2.length ≤ j q + r.length ∧ j q ≤ q.1.length + q.2.length ∧
      j q ≤ q.1.length + (l.length - A.length) ∧
      q.1.length ≤ j q + (A.length - l.length) := rank_rectangle nd cut hq
  have bp := bounds hp
  have bx := bounds hx
  have by' := bounds hy
  refine ⟨p,hp,key,le_min bp.1 (by omega),le_min bp.2.1 (by omega),?_⟩
  intro no
  have off {q} (hq : q ∈ P) (f : F (q.1++q.2) = k.1) (u : q.1.length = k.2) :
      j q ≠ k.2 := by
    intro v
    apply no
    exact mem_filter.mpr ⟨hk,mem_filter.mpr ⟨mem_image.mpr
      ⟨q,hq,Prod.ext (Prod.ext f u) v⟩,ok⟩⟩
  rcases lt_or_gt_of_ne (off hp fp ip) with a|a
  · have b : y.1.length ≠ k.2 := fun e => off hy fy e (by omega)
    refine ⟨by omega,y,hy,fy,Or.inr ⟨by omega,a,by omega⟩⟩
  · have b : x.1.length ≠ k.2 := fun e => off hx fx e (by omega)
    refine ⟨by omega,x,hx,fx,Or.inl ⟨by omega,by omega,a⟩⟩
/-- Keep only masks no longer than the number of outside positions.
A nonloop interval hit cannot use its type's least old rank for a
rightward move or its greatest for a leftward move. This still works
when the occurrence at that extremal rank would itself be blocked.
The distinct ranks and the branching inside those ranks use disjoint
parts of the collision count on the truncated mask space. -/
theorem collision_budget {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {A B l r : List ℕ} (nd : (A++B).Nodup) (cut : A++B = l++r) :
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J : Finset (List ℕ × ℕ) := T.image fun z => (z.1.1,z.2)
    let L := K.filter fun k => (k,k.2) ∈ E
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    let M := P.filter fun p => p.1.length + p.2.length ≤
      (l++r).length - Nat.dist l.length A.length
    let U : Finset (List ℕ × ℕ) := M.image fun p => (F (p.1++p.2),p.1.length)
    let I : Finset (List ℕ × ℕ) := (M.filter fun p => p.1.length ≤ l.length ∧ p.2.length ≤ r.length).image
      fun p => (F (p.1++p.2),p.1.length)
    let H := (K ∩ I).filter fun (k : List ℕ × ℕ) => ∃ u ∈ U, u.1 = k.1 ∧
      (A.length ≤ l.length → u.2 < k.2) ∧ (l.length < A.length → k.2 < u.2)
    let D := U.image Prod.fst
    let V : Finset ((List ℕ × ℕ) × ℕ) := M.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let G := U.filter fun k => ∃ i j, (k,i) ∈ V ∧ (k,j) ∈ V ∧ i ≠ j
    C ⊆ L ∪ H ∧ (L ∪ H).card + D.card ≤ L.card + U.card ∧
      (H \ L).card + D.card + G.card ≤ M.card := by
  intro P T E K J L C M U I H D V G
  let N := H \ L
  have len := congrArg List.length cut
  rw [List.length_append,List.length_append] at len
  have cover : C ⊆ L ∪ H := by
    intro k hc
    by_cases off : k ∈ L
    · exact mem_union_left _ off
    apply mem_union_right
    obtain ⟨p,hp,key,hl,hr,more⟩ := interval_support hf nd cut k hc
    obtain ⟨q,hq,f,ord⟩ := (more off).2
    have ip : p.1.length = k.2 := congrArg Prod.snd key
    have fp : F (p.1++p.2) = k.1 := congrArg Prod.fst key
    have size := ((hf _ _).mp (f.trans fp.symm)).1
    rw [List.length_append,List.length_append] at size
    have sm : p.1.length + p.2.length ≤ (l++r).length - Nat.dist l.length A.length := by
      rw [List.length_append,Nat.dist]
      omega
    have mp : p ∈ M := mem_filter.mpr ⟨hp,sm⟩
    have mq : q ∈ M := mem_filter.mpr ⟨hq,size.le.trans sm⟩
    have hi : k ∈ I :=
      mem_image.mpr ⟨p,mem_filter.mpr ⟨mp,(le_min_iff.mp hl).2,(le_min_iff.mp hr).2⟩,key⟩
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hc).1,hi⟩,
      (F (q.1++q.2),q.1.length),mem_image.mpr ⟨q,mq,rfl⟩,f,?_⟩
    have motion := rank_rectangle nd cut hp
    dsimp only at ord ⊢
    rcases ord with a|a <;> constructor <;> intro h <;> omega
  have sub : N ⊆ U := by
    intro k hk
    have i := (mem_inter.mp (mem_filter.mp (mem_sdiff.mp hk).1).1).2
    obtain ⟨p,hp,e⟩ := mem_image.mp i
    exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,e⟩
  have onto : D ⊆ (U \ N).image Prod.fst := by
    intro t ht
    let S := U.filter fun k => k.1 = t
    obtain ⟨p,hp,ep⟩ := mem_image.mp ht
    have nonempty : S.Nonempty := ⟨p,mem_filter.mpr ⟨hp,ep⟩⟩
    by_cases dir : A.length ≤ l.length
    · obtain ⟨x,hx,ex⟩ := exists_min_image S Prod.snd nonempty
      obtain ⟨mem,eq⟩ := mem_filter.mp hx
      refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem,?_⟩,eq⟩
      intro bad
      obtain ⟨y,hy,e,d,_⟩ := (mem_filter.mp (mem_sdiff.mp bad).1).2
      exact (d dir).not_ge (ex y (mem_filter.mpr ⟨hy,e.trans eq⟩))
    · obtain ⟨x,hx,ex⟩ := exists_max_image S Prod.snd nonempty
      obtain ⟨mem,eq⟩ := mem_filter.mp hx
      refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem,?_⟩,eq⟩
      intro bad
      obtain ⟨y,hy,e,_,d⟩ := (mem_filter.mp (mem_sdiff.mp bad).1).2
      exact (d (by omega)).not_ge (ex y (mem_filter.mpr ⟨hy,e.trans eq⟩))
  have first : (H \ L).card + D.card ≤ U.card := by
    have a : D.card ≤ (U \ N).card := (card_le_card onto).trans card_image_le
    have b := card_sdiff_add_card_eq_card sub
    change N.card + _ ≤ _
    omega
  have inc : L ∪ H ⊆ N ∪ L := by
    intro k hk
    by_cases h : k ∈ L
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_union.mp hk).resolve_left h,h⟩)
  have c : (L ∪ H).card ≤ (H \ L).card + L.card :=
    (card_le_card inc).trans (card_union_le N L)
  have ev : V.image Prod.fst = U := by
    dsimp only [V]
    rw [Finset.image_image]
    rfl
  have sum := two_marks V
  dsimp only at sum
  rw [ev] at sum
  have count : U.card + G.card ≤ M.card := sum.trans card_image_le
  exact ⟨cover,by omega,by omega⟩
/-- When there is just one position outside on each side, even
the interval relaxation has at most two hits. A two-letter type
present in the short deck rules out the corresponding one-letter key. -/
theorem two_outside {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {A B l r : List ℕ} (nd : (A++B).Nodup) (cut : A++B = l++r)
    (left : min A.length l.length = 1) (right : min B.length r.length = 1) :
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J : Finset (List ℕ × ℕ) := T.image fun z => (z.1.1,z.2)
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    C.card ≤ 2 := by
  intro P T E K J C
  let X := (A++B).sublists.toFinset.image F
  let up : List ℕ × ℕ := if F [0,1] ∈ X then (F [0,1],1) else (F [0],1)
  let down : List ℕ × ℕ := if F [1,0] ∈ X then (F [1,0],1) else (F [0],0)
  have one (x : ℕ) : F [x] = F [0] := by
    rw [hf,get_iff]
    refine ⟨rfl,?_⟩
    intro i j hi hj
    simp at hi hj
    subst i j
    simp
  have pair (x y a b : ℕ) (e : x < y ↔ a < b) (d : y < x ↔ b < a) :
      F [x,y] = F [a,b] := by
    rw [hf,get_iff]
    refine ⟨rfl,?_⟩
    intro i j hi hj
    simp at hi hj
    interval_cases i <;> interval_cases j <;> simp [List.getD,e,d]
  have form (s : List ℕ) (h : s.length ≤ 1) : s = [] ∨ ∃ x, s = [x] := by
    match s with
    | [] => exact Or.inl rfl
    | [x] => exact Or.inr ⟨x,rfl⟩
    | x::y::t => simp at h
  have sub : C ⊆ ({up,down} : Finset (List ℕ × ℕ)) := by
    intro k hk
    obtain ⟨⟨s,t⟩,hp,key,hs,ht,_⟩ := interval_support hf nd cut k hk
    change (F (s++t),s.length) = k at key
    subst k
    obtain ⟨⟨u,j⟩,he,eq⟩ := mem_image.mp (mem_filter.mp hk).1
    change u = (F (s++t),s.length) at eq
    subst u
    have no {a b : List ℕ} (lo : ∀ z ∈ a++b, z < 1)
        (e : (F (a++b),a.length) = (F (s++t),s.length)) : F (a++1::b) ∉ X := by
      intro yes
      apply (mem_filter.mp he).2
      exact e ▸ (blocked_iff hf lo).mp yes
    rw [left] at hs
    rw [right] at ht
    have xy : (s++t).Sublist (A++B) :=
      (split_pair.mp hp).1.append (split_pair.mp hp).2
    rw [mem_insert,mem_singleton]
    rcases form s hs with rfl|⟨x,rfl⟩ <;> rcases form t ht with rfl|⟨y,rfl⟩
    · exfalso
      cases A with
      | nil => simp at left
      | cons z zs =>
        apply (mem_filter.mp he).2
        exact ⟨[],[],z,(List.nil_sublist _).cons_cons z,by simp,rfl⟩
    · have h : F [1,0] ∉ X := no (a:=[]) (b:=[0]) (by simp) (by simp [one y])
      right
      simp [down,h,one y]
    · have h : F [0,1] ∉ X := no (a:=[0]) (b:=[]) (by simp) (by simp [one x])
      left
      simp [up,h,one x]
    · have ne : x ≠ y := by simpa using nd.sublist xy
      have yes : F [x,y] ∈ X := in_deck F xy
      rcases lt_or_gt_of_ne ne with h|h
      · have e := pair x y 0 1 (by omega) (by omega)
        rw [e] at yes
        left
        simp [up,yes,e]
      · have e := pair x y 1 0 (by omega) (by omega)
        rw [e] at yes
        right
        simp [down,yes,e]
  exact (card_le_card sub).trans (card_le_two)
/-- In the remaining interior cases, interval hits with a loop or a
unique outgoing mark fit in the outside masks. -/
def H1 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
    ∀ m : ℕ, 32 ≤ m → ∀ A B l r : List ℕ, row m = A++m::B → A++B = l++r →
    (0 < A.length ∧ 0 < B.length ∧ 0 < l.length ∧ 0 < r.length ∧ A.length ≠ l.length ∧
      3 ≤ (l++r).length - Nat.dist l.length A.length) →
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J : Finset (List ℕ × ℕ) := T.image fun z => (z.1.1,z.2)
    let L := K.filter fun k => (k,k.2) ∈ E
    let Q := K.filter fun k => ∃ i j, (k,i) ∈ E ∧ (k,j) ∈ E ∧ i ≠ j
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    let R := (C ∩ Q) \ L
    let M := P.filter fun p => p.1.length + p.2.length ≤
      (l++r).length - Nat.dist l.length A.length
    let U : Finset (List ℕ × ℕ) := M.image fun p => (F (p.1++p.2),p.1.length)
    let I : Finset (List ℕ × ℕ) := (M.filter fun p => p.1.length ≤ l.length ∧ p.2.length ≤ r.length).image
      fun p => (F (p.1++p.2),p.1.length)
    let H := (K ∩ I).filter fun (k : List ℕ × ℕ) => ∃ u ∈ U, u.1 = k.1 ∧
      (A.length ≤ l.length → u.2 < k.2) ∧ (l.length < A.length → k.2 < u.2)
    2 ^ ((l++r).length - Nat.dist l.length A.length) < (L ∪ H).card →
    (C \ R).card ≤ 2 ^ ((l++r).length - Nat.dist l.length A.length)

/-- In the same cases at distance at least two, at most half the
branching keys are loop-free interval hits. -/
def H2 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
    ∀ m : ℕ, 32 ≤ m → ∀ A B l r : List ℕ, row m = A++m::B → A++B = l++r →
    (0 < A.length ∧ 0 < B.length ∧ 0 < l.length ∧ 0 < r.length ∧ A.length ≠ l.length ∧
      3 ≤ (l++r).length - Nat.dist l.length A.length) →
    2 ≤ Nat.dist l.length A.length →
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J : Finset (List ℕ × ℕ) := T.image fun z => (z.1.1,z.2)
    let L := K.filter fun k => (k,k.2) ∈ E
    let Q := K.filter fun k => ∃ i j, (k,i) ∈ E ∧ (k,j) ∈ E ∧ i ≠ j
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    let R := (C ∩ Q) \ L
    let M := P.filter fun p => p.1.length + p.2.length ≤
      (l++r).length - Nat.dist l.length A.length
    let U : Finset (List ℕ × ℕ) := M.image fun p => (F (p.1++p.2),p.1.length)
    let I : Finset (List ℕ × ℕ) := (M.filter fun p => p.1.length ≤ l.length ∧ p.2.length ≤ r.length).image
      fun p => (F (p.1++p.2),p.1.length)
    let H := (K ∩ I).filter fun (k : List ℕ × ℕ) => ∃ u ∈ U, u.1 = k.1 ∧
      (A.length ≤ l.length → u.2 < k.2) ∧ (l.length < A.length → k.2 < u.2)
    2 ^ ((l++r).length - Nat.dist l.length A.length) < (L ∪ H).card →
    2 * R.card ≤ Q.card

/-- An exact identity on a single arbitrary permutation. The two
error terms are missing ranks inside the interval and marks after
the second. No assumption on the generation of the row is made. -/
theorem correction {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {A B a b : List ℕ} {m : ℕ} (roweq : A++m::B = a++b)
    (nd : (a++b).Nodup) (low : ∀ x ∈ A++B, x < m) :
    let l := a.filter (· < m)
    let r := b.filter (· < m)
    let X := (l++r).sublists.toFinset.image F
    let Y := (a++b).sublists.toFinset.image F
    let Z := (l++(m+1)::r).sublists.toFinset.image F
    let S := a.sublists.toFinset ×ˢ b.sublists.toFinset
    let W := (S.filter fun p => F (p.1++p.2) ∉ X).image fun p => (F (p.1++p.2), p.1.length)
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J := T.image fun z => (z.1.1,z.2)
    let Q := K.filter fun k => ∃ i j, (k,i) ∈ E ∧ (k,j) ∈ E ∧ i ≠ j
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    2 * (Y ∩ Z).card + (Y \ X).card + 2 * (C \ J).card +
      (E.card - (K.card + Q.card)) + Q.card =
      2 * X.card + 2 * C.card + W.card := by
  intro l r X Y Z S W P T E K J Q C
  obtain ⟨ky,kw,hit⟩ := marked_model hf roweq nd low
  have identity : 2 * (K ∩ J).card + K.card + 2 * (C \ J).card +
      (E.card - (K.card + Q.card)) + Q.card = 2 * C.card + E.card :=
    (interval_account E J).2.2
  change (Y \ X).card = K.card at ky
  change W.card = E.card at kw
  change (Y ∩ Z).card = X.card + (K ∩ J).card at hit
  omega

/-- A sufficient criterion using only the shorter permutation. The
tests are needed only for distinct interior cuts with at least three
outside positions and enough repeated types. The second test is
automatic at distance one. -/
theorem cut_balance {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {A B a b : List ℕ} {m : ℕ} (roweq : A++m::B = a++b)
    (nd : (a++b).Nodup) (low : ∀ x ∈ A++B, x < m) :
    let l := a.filter (· < m)
    let r := b.filter (· < m)
    let X := (l++r).sublists.toFinset.image F
    let Y := (a++b).sublists.toFinset.image F
    let Z := (l++(m+1)::r).sublists.toFinset.image F
    let S := a.sublists.toFinset ×ˢ b.sublists.toFinset
    let W := (S.filter fun p => F (p.1++p.2) ∉ X).image fun p => (F (p.1++p.2), p.1.length)
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J := T.image fun z => (z.1.1,z.2)
    let L := K.filter fun k => (k,k.2) ∈ E
    let Q := K.filter fun k => ∃ i j, (k,i) ∈ E ∧ (k,j) ∈ E ∧ i ≠ j
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    let R := (C ∩ Q) \ L
    let M := P.filter fun p => p.1.length + p.2.length ≤
      (l++r).length - Nat.dist l.length A.length
    let U : Finset (List ℕ × ℕ) := M.image fun p => (F (p.1++p.2),p.1.length)
    let I : Finset (List ℕ × ℕ) := (M.filter fun p => p.1.length ≤ l.length ∧ p.2.length ≤ r.length).image
      fun p => (F (p.1++p.2),p.1.length)
    let H := (K ∩ I).filter fun (k : List ℕ × ℕ) => ∃ u ∈ U, u.1 = k.1 ∧
      (A.length ≤ l.length → u.2 < k.2) ∧ (l.length < A.length → k.2 < u.2)
    let outside := 2 ^ ((l++r).length - Nat.dist l.length A.length)
    (outside < (L ∪ H).card →
      (0 < A.length ∧ 0 < B.length ∧ 0 < l.length ∧ 0 < r.length ∧ A.length ≠ l.length ∧
      3 ≤ (l++r).length - Nat.dist l.length A.length) →
      (C \ R).card ≤ outside ∧ (2 ≤ Nat.dist l.length A.length → 2 * R.card ≤ Q.card)) →
    2 * (Y ∩ Z).card + (Y \ X).card ≤ 2 * X.card + 2 * outside + W.card := by
  intro l r X Y Z S W P T E K J L Q C R M U I H outside tests
  have short : (A++B).Nodup := by
    rw [← roweq] at nd
    exact nd.sublist ((List.Sublist.refl (A++B)).middle m)
  have cut : A++B = l++r := by
    have ha : A.filter (· < m) = A :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (low x (List.mem_append_left _ hx))
    have hb : B.filter (· < m) = B :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (low x (List.mem_append_right _ hx))
    dsimp only [l,r]
    rw [← List.filter_append,← roweq,List.filter_append,ha,List.filter_cons]
    simp [hb]
  have formula : 2 * (Y ∩ Z).card + (Y \ X).card + 2 * (C \ J).card +
      (E.card - (K.card + Q.card)) + Q.card =
      2 * X.card + 2 * C.card + W.card := correction hf roweq nd low
  by_cases h : 0 < A.length ∧ 0 < B.length ∧ 0 < l.length ∧ 0 < r.length ∧ A.length ≠ l.length
  case neg =>
    have only : C ⊆ L := by
      intro k hk
      obtain ⟨_,_,_,_,_,cross⟩ := interval_support hf short cut k hk
      by_contra off
      exact h (cross off).1
    have le : C.card ≤ outside :=
      (card_le_card only).trans (loop_budget F short cut).1
    omega
  by_cases sz : 3 ≤ (l++r).length - Nat.dist l.length A.length
  case neg =>
    have len := congrArg List.length cut
    rw [List.length_append,List.length_append] at len
    rw [List.length_append,Nat.dist] at sz
    have left : min A.length l.length = 1 := by omega
    have right : min B.length r.length = 1 := by omega
    have few : C.card ≤ 2 := two_outside hf short cut left right
    have size : (l++r).length - Nat.dist l.length A.length = 2 := by
      rw [List.length_append,Nat.dist]
      omega
    have budget : outside = 4 := by dsimp only [outside]; rw [size]; rfl
    omega
  by_cases many : outside < (L ∪ H).card
  case neg =>
    have bound : C.card ≤ (L ∪ H).card := card_le_card (collision_budget hf short cut).1
    omega
  obtain ⟨h1,h2⟩ := tests many ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,sz⟩
  have q : 2 * R.card ≤ Q.card := by
    by_cases hd : 2 ≤ Nat.dist l.length A.length
    · exact h2 hd
    have empty : R = ∅ := (loop_budget F short cut).2 (by omega)
    simp [empty]
  have sr : R ⊆ C := (sdiff_subset).trans inter_subset_left
  have sum := card_sdiff_add_card_eq_card sr
  omega

/-- The row rule is used only here to supply a permutation and the
two proposed estimates on its shortened rank data. -/
theorem main : H1 → H2 → OMA.R_oeis_a371823_R2_H2_R2.H2 := by
  intro h₁ h₂ F hf m hm a b he
  have perm := row_perm m
  rw [he] at perm
  have full : (a++b).toFinset = Icc 1 m := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_Icc.mpr (perm.2.2 x (List.mem_toFinset.mp hx))
    · rw [List.toFinset_card_of_nodup perm.2.1,perm.1]
      simp
  have mem : m ∈ a++b := List.mem_toFinset.mp (by rw [full]; exact mem_Icc.mpr ⟨by omega,le_rfl⟩)
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp mem
  have old : (A++m::B).Nodup := eq ▸ perm.2.1
  have notA : m ∉ A := fun h => (List.nodup_append.mp old).2.2 _ h _ (List.mem_cons_self) rfl
  have notB : m ∉ B := (List.nodup_cons.mp (List.nodup_append.mp old).2.1).1
  have low : ∀ x ∈ A++B, x < m := by
    intro x hx
    have hy := ((List.Sublist.refl (A++B)).middle m).subset hx
    rw [← eq] at hy
    apply lt_of_le_of_ne (perm.2.2 x hy).2
    rintro rfl
    exact (List.mem_append.mp hx).elim notA notB
  have ha : A.filter (· < m) = A :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (low x (List.mem_append_left _ hx))
  have hb : B.filter (· < m) = B :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (low x (List.mem_append_right _ hx))
  have cut : A++B = a.filter (· < m) ++ b.filter (· < m) := by
    rw [← List.filter_append,eq,List.filter_append,ha,List.filter_cons]
    simp [hb]
  have pos : (a++b).idxOf m = A.length := by
    rw [eq,List.idxOf_append_of_notMem notA,List.idxOf_cons_self,Nat.add_zero]
  dsimp only
  rw [pos]
  exact cut_balance hf eq.symm perm.2.1 low fun many hi =>
    ⟨h₁ F hf m hm A B _ _ (he.trans eq) cut hi many,
     fun hd => h₂ F hf m hm A B _ _ (he.trans eq) cut hi hd many⟩

end OMA.R_oeis_a371823_R2_H2_R2_H2_R1

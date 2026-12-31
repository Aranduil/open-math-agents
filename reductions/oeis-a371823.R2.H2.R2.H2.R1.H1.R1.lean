import OMAReductions.R_oeis_a371823_R2_H2_R2_H2_R1

-- Reduction oeis-a371823.R2.H2.R2.H2.R1.H1.R1 of step oeis-a371823.R2.H2.R2.H2.R1.H1
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# Cyclic obstructions for the exterior budget

The parent is #405918. We use the greedy rows of the formal statement
(#131700, T. Scheuerle's OEIS A371822 and A371823), the peak model and
cyclic lemmas of @qtyan0721 (#390177 and #373851), and the rank argument
after @bdharris26 (#205871). We use the written tie rule throughout.

The three obligations are independent. First certify two rows. Then
check a finite extremal inequality on permutations of size at most ten
using one rotation of a fixed 33-letter word. Finally handle the original
exceptional keys only at exterior widths at least eleven.

In the finite problem each pair is a bottom word and a cut. Inserting a
maximum there gives a word which must be absent from the small rotation.
It must also be absent from every bottom in the family. This last condition
allows a matching discount when counting missing peaks alone is too weak.
The two ends can have different witnesses. The rotation is common to all
keys. No identification of the formal recursion with printed data is used.
-/

namespace OMA.R_oeis_a371823_R2_H2_R2_H2_R1_H1_R1
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2 OMA.R_oeis_a371823_R2_H2_R2
open OMA.R_oeis_a371823_R2_H2_R2_H2_R1 Finset
open scoped Classical

def H1 : Prop :=
  row 32 = [12,25,4,17,30,9,22,14,1,27,6,19,32,11,24,16,3,29,8,21,13,26,5,18,31,10,23,2,15,28,7,20] ∧
  row 33 = [13,26,5,18,31,10,23,2,15,28,7,20,33,12,25,4,17,30,9,22,14,1,27,6,19,32,11,24,16,3,29,8,21]

def H2 : Prop :=
  let z : List ℕ :=
    [13,26,5,18,31,10,23,2,15,28,7,20,33,12,25,4,17,30,9,22,14,1,27,6,19,32,11,24,16,3,29,8,21]
  ∀ s t : ℕ, 0 < s → 0 < t → s+t ≤ 10 →
    ∀ j < 33, ∀ α ∈ (List.range s).permutations, ∀ β ∈ (List.range t).permutations,
    ∀ V : Finset (List ℕ × ℕ),
    (∀ p ∈ V,
      let w := p.1
      let i := p.2
      let d := w.take i ++ w.length :: w.drop i
      w.length ≤ s+t ∧ w.Perm (List.range w.length) ∧ i ≤ w.length ∧
      (∃ u, u.Sublist α ∧ SamePattern u (w.take i)) ∧
      (∃ u, u.Sublist β ∧ SamePattern u (w.drop i)) ∧
      (∀ u, u.Sublist (z.rotate j) → ¬ SamePattern u d) ∧
      (∀ q ∈ V, ∀ u, u.Sublist q.1 → ¬ SamePattern u d)) → V.card ≤ 2^(s+t)

def H3 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
    ∀ m : ℕ, 32 ≤ m → ∀ A B l r : List ℕ, row m = A++m::B → A++B = l++r →
    (0 < A.length ∧ 0 < B.length ∧ 0 < l.length ∧ 0 < r.length ∧ A.length ≠ l.length ∧
      11 ≤ (l++r).length - Nat.dist l.length A.length) →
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

theorem consecutive {k r : ℕ} (hk : 1 ≤ k) (h : k ≤ r) :
    (row k).IsRotated ((row r).filter (· ≤ k)) := by
  induction r, h using Nat.le_induction with
  | base =>
    have e : (row k).filter (· ≤ k) = row k := by
      apply List.filter_eq_self.mpr
      intro z hz
      simpa using ((row_perm k).2.2 z hz).2
    rw [e]
  | succ r h ih =>
    have hm := (next_optimal (r+1) (by omega)).1
    obtain ⟨i,_,rot⟩ := from_candidate hm
    have step := rotated_filter rot (· ≤ k)
    rw [insertAt,List.filter_append,List.filter_cons,if_neg (by simp; omega),
      ← List.filter_append,List.take_append_drop] at step
    exact ih.trans step

theorem after_peak {k m : ℕ} (hk : 1 ≤ k) (lt : k < m) {A B : List ℕ}
    (eq : row m = A ++ m :: B) :
    (row k).IsRotated ((A ++ B).filter (· ≤ k)) := by
  have t := consecutive hk lt.le
  rw [eq,List.filter_append,List.filter_cons,if_neg (by simp; omega),
    ← List.filter_append] at t
  exact t

theorem obstruction {k m : ℕ} (hk : 1 ≤ k) (lt : k < m) {A B : List ℕ}
    (eq : row m = A ++ m :: B) (F : List ℕ → List ℕ) :
    ∃ j ≤ (row k).length, ∀ p,
      F p ∉ (A ++ B).sublists.toFinset.image F →
      F p ∉ ((row k).rotate j).sublists.toFinset.image F := by
  obtain ⟨j,hj,rot⟩ := List.isRotated_iff_mod.mp (after_peak hk lt eq)
  refine ⟨j,hj,?_⟩
  rw [rot]
  intro p miss seen
  exact miss ((mono_deck F (List.filter_sublist)) seen)

variable {F : List ℕ → List ℕ}

theorem project_prefix (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {a b u v : List ℕ} (matchcode : F (a++b) = F (u++v))
    (len : a.length ≤ u.length) : F a = F (u.take a.length) := by
  obtain ⟨_,h⟩ := get_iff.mp ((hf _ _).mp matchcode)
  apply (hf _ _).mpr
  apply get_iff.mpr
  have lt : (u.take a.length).length = a.length := by simp [len]
  refine ⟨lt.symm,?_⟩
  intro i j hi hj
  have e := h i j (by simp; omega) (by simp; omega)
  rw [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ hj,
      List.getD_append _ _ _ _ (hi.trans_le len),List.getD_append _ _ _ _ (hj.trans_le len)] at e
  rw [List.getD_eq_getElem _ _ (show i < (u.take a.length).length by omega),
    List.getD_eq_getElem _ _ (show j < (u.take a.length).length by omega),
    List.getElem_take,List.getElem_take]
  rw [List.getD_eq_getElem _ _ (hi.trans_le len),List.getD_eq_getElem _ _ (hj.trans_le len)] at e
  exact e

theorem project_suffix (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {a b u v : List ℕ} (matchcode : F (a++b) = F (u++v))
    (len : u.length ≤ a.length) : F b = F (v.drop (a.length-u.length)) := by
  obtain ⟨hl,h⟩ := get_iff.mp ((hf _ _).mp matchcode)
  simp only [List.length_append] at hl
  apply (hf _ _).mpr
  apply get_iff.mpr
  have lt : (v.drop (a.length-u.length)).length = b.length := by rw [List.length_drop]; omega
  refine ⟨lt.symm,?_⟩
  intro i j hi hj
  have e := h (a.length+i) (a.length+j) (by simp [hi]) (by simp [hj])
  rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),
      Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
      show a.length+i-u.length = a.length-u.length+i by omega,
      show a.length+j-u.length = a.length-u.length+j by omega] at e
  rw [List.getD_eq_getElem _ _ (show i < (v.drop (a.length-u.length)).length by omega),
    List.getD_eq_getElem _ _ (show j < (v.drop (a.length-u.length)).length by omega),
    List.getElem_drop,List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (show a.length-u.length+i < v.length by omega),
      List.getD_eq_getElem _ _ (show a.length-u.length+j < v.length by omega)] at e
  exact e


theorem projections (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {a b l r x y : List ℕ} (nd : (l++r).Nodup)
    (sx : x.Sublist (l++r)) (sy : y.Sublist (l++r))
    (ex : F (a++b) = F x) (ey : F (a++b) = F y)
    (lo : (x.filter (fun z => decide (z ∈ l))).length ≤ a.length)
    (hi : a.length ≤ (y.filter (fun z => decide (z ∈ l))).length) :
    F a ∈ l.sublists.toFinset.image F ∧ F b ∈ r.sublists.toFinset.image F := by
  obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp sx
  obtain ⟨c,d,rfl,hc,hd⟩ := List.sublist_append_iff.mp sy
  rw [split_count nd hu hv] at lo
  rw [split_count nd hc hd] at hi
  rw [project_prefix hf ey hi,project_suffix hf ex lo]
  exact ⟨in_deck F ((List.take_sublist _ _).trans hc),
         in_deck F ((List.drop_sublist _ _).trans hv)⟩

theorem interval_transfer
    (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {A B l r : List ℕ} {k m : ℕ} (hk : 1 ≤ k) (lt : k < m)
    (eq : row m = A ++ m::B) (cut : A++B = l++r)
    (nd : (A++B).Nodup) (low : ∀ x ∈ A++B, x < m) :
    let P := A.sublists.toFinset ×ˢ B.sublists.toFinset
    let T := P.image fun p =>
      ((F (p.1++p.2),p.1.length), ((p.1++p.2).filter (fun x => decide (x ∈ l))).length)
    let E := T.filter fun z => ¬ ∃ u v x, (u++x::v).Sublist (A++B) ∧
      (∀ y ∈ u++v, y < x) ∧ (F (u++v),u.length) = z.1
    let K := E.image Prod.fst
    let J : Finset (List ℕ × ℕ) := T.image fun z => (z.1.1,z.2)
    let C := K.filter fun (k : List ℕ × ℕ) =>
      (∃ i : ℕ, (k.1,i) ∈ J ∧ i ≤ k.2) ∧ (∃ j : ℕ, (k.1,j) ∈ J ∧ k.2 ≤ j)
    ∃ j ≤ (row k).length, ∀ U : Finset (List ℕ),
      (∀ a b : List ℕ, (a++m::b).Nodup → (∀ x ∈ a++b, x < m) →
        F a ∈ A.sublists.toFinset.image F ∩ l.sublists.toFinset.image F → F b ∈ B.sublists.toFinset.image F ∩ r.sublists.toFinset.image F →
        F (a++b) ∈ (A++B).sublists.toFinset.image F → F (a++m::b) ∉ (A++B).sublists.toFinset.image F →
        F (a++m::b) ∉ ((row k).rotate j).sublists.toFinset.image F →
        F (a++m::b) ∈ U) → C.card ≤ U.card := by
  intro P T E K J C
  obtain ⟨j,hj,miss⟩ := obstruction hk lt eq F
  refine ⟨j,hj,?_⟩
  intro U cover
  let key := fun p : List ℕ × List ℕ => (F (p.1++p.2),p.1.length)
  let peak := fun p : List ℕ × List ℕ => F (p.1++m::p.2)
  let S := P.filter fun p => key p ∈ C
  have old : (A++m::B).Nodup := by rw [← eq]; exact (row_perm m).2.1
  have both (p) (hp : p ∈ P) : (p.1++p.2).Sublist (A++B) :=
    (split_pair.mp hp).1.append (split_pair.mp hp).2
  have bound (p) (hp : p ∈ P) : ∀ x ∈ p.1++p.2, x < m :=
    fun x hx => low x ((both p hp).subset hx)
  have same : (S.image key).card = (S.image peak).card := by
    apply image_size
    intro p hp q hq
    exact (peak_key hf (bound p (mem_filter.mp hp).1) (bound q (mem_filter.mp hq).1)).symm
  have incl : C ⊆ S.image key := by
    intro z hz
    obtain ⟨p,hp,e,-⟩ := interval_support hf nd cut z hz
    have keyeq : key p = z := e
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by rw [keyeq]; exact hz⟩,keyeq⟩
  refine (card_le_card incl).trans (same.le.trans (card_le_card ?_))
  intro val hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  obtain ⟨pP,pC⟩ := mem_filter.mp hp
  obtain ⟨ka,⟨u,hu,lo⟩,v,hv,hi⟩ := mem_filter.mp pC
  obtain ⟨w,hw,ew⟩ := mem_image.mp ka
  have de : w.1 = key p := ew
  have no : peak p ∉ (A++B).sublists.toFinset.image F := by
    intro h
    have bad := (blocked_iff hf (bound p pP)).mp h
    apply (mem_filter.mp hw).2
    rw [de]
    exact bad
  have read (i : ℕ) (h : ((key p).1,i) ∈ J) :
      ∃ x : List ℕ, x.Sublist (l++r) ∧ F (p.1++p.2) = F x ∧
        (x.filter (fun a => decide (a ∈ l))).length = i := by
    obtain ⟨z,hz,ez⟩ := mem_image.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    have sub := both q hq
    rw [cut] at sub
    exact ⟨_,sub,(Prod.mk.inj ez).1.symm,(Prod.mk.inj ez).2⟩
  obtain ⟨x,hx,ex,rx⟩ := read u hu
  obtain ⟨y,hy,ey,ry⟩ := read v hv
  have ndr : (l++r).Nodup := cut ▸ nd
  obtain ⟨ml,mr⟩ := projections hf ndr hx hy ex ey (rx.le.trans lo) (hi.trans ry.ge)
  obtain ⟨a,b⟩ := split_pair.mp pP
  exact cover p.1 p.2 (old.sublist (a.append (b.cons_cons m))) (bound p pP)
    (mem_inter.mpr ⟨in_deck F a,ml⟩) (mem_inter.mpr ⟨in_deck F b,mr⟩)
    (in_deck F (both p pP)) no (miss _ no)

/-- Simultaneously standardize every subsequence, using zero-based ranks.
Compare the rank argument in OMA reduction R2 by qtyan0721, after bdharris26. -/
theorem renumber (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {w : List ℕ} (nd : w.Nodup) :
    ∃ f : ℕ → ℕ, (w.map f).Perm (List.range w.length) ∧
      ∀ u : List ℕ, u.Sublist w → F u = F (u.map f) := by
  let f := fun x : ℕ => (w.toFinset.filter (· < x)).card
  have strict {x y : ℕ} (hx : x ∈ w) (lt : x < y) : f x < f y := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro z hz
      have h := mem_filter.mp hz
      exact mem_filter.mpr ⟨h.1,h.2.trans lt⟩
    intro e
    have h : x ∈ w.toFinset.filter (· < y) := mem_filter.mpr ⟨List.mem_toFinset.mpr hx,lt⟩
    rw [← e] at h
    exact (lt_irrefl x) (mem_filter.mp h).2
  have inj : (w.map f).Nodup := by
    refine List.Nodup.map_on ?_ nd
    intro x hx y hy e
    rcases lt_trichotomy x y with l|r|l
    · exact ((strict hx l).ne e).elim
    · exact r
    · exact ((strict hy l).ne e.symm).elim
  have full : (w.map f).toFinset = range w.length := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      apply mem_range.mpr
      rw [← List.toFinset_card_of_nodup nd]
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro e
      have h := List.mem_toFinset.mpr hx
      rw [← e] at h
      exact (lt_irrefl x) (mem_filter.mp h).2
    · rw [card_range,List.toFinset_card_of_nodup inj,List.length_map]
  refine ⟨f,(List.perm_ext_iff_of_nodup inj List.nodup_range).mpr ?_,?_⟩
  · intro x
    rw [← List.mem_toFinset,full,mem_range,List.mem_range]
  intro u hu
  apply (hf _ _).mpr
  apply get_iff.mpr
  refine ⟨(List.length_map f).symm,?_⟩
  intro i j hi hj
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
    List.getD_eq_getElem _ _ (show i < (u.map f).length by simpa using hi),
    List.getD_eq_getElem _ _ (show j < (u.map f).length by simpa using hj),
    List.getElem_map,List.getElem_map]
  have mi : u[i] ∈ w := hu.subset (List.getElem_mem _)
  have mj : u[j] ∈ w := hu.subset (List.getElem_mem _)
  refine ⟨strict mi,?_⟩
  intro e
  rcases lt_trichotomy u[i] u[j] with h|h|h
  · exact h
  · exact (e.ne (congrArg f h)).elim
  · exact (asymm e (strict mj h)).elim

/-- The small exterior permutations in the certificate can be chosen
independently. No comparisons between opposite sides are assumed. -/
theorem standard_deck (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {w : List ℕ} (nd : w.Nodup) :
    ∃ v ∈ (List.range w.length).permutations, w.sublists.toFinset.image F = v.sublists.toFinset.image F := by
  obtain ⟨f,p,h⟩ := renumber hf nd
  refine ⟨w.map f,List.mem_permutations.mpr p,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have hs := List.mem_sublists.mp (List.mem_toFinset.mp hu)
    rw [h u hs]
    exact in_deck F (hs.map f)
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := List.sublist_map_iff.mp (List.mem_sublists.mp (List.mem_toFinset.mp hv))
    rw [← h u hu]
    exact in_deck F hu

theorem shorter_deck (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {u v : List ℕ} (hu : u.Nodup) (hv : v.Nodup) :
    ∃ α ∈ (List.range (min u.length v.length)).permutations, u.sublists.toFinset.image F ∩ v.sublists.toFinset.image F ⊆ α.sublists.toFinset.image F := by
  rcases le_total u.length v.length with e|e
  · obtain ⟨α,hα,dα⟩ := standard_deck hf hu
    rw [min_eq_left e]
    exact ⟨α,hα,fun _ h => dα ▸ (mem_inter.mp h).1⟩
  · obtain ⟨β,hβ,dβ⟩ := standard_deck hf hv
    rw [min_eq_right e]
    exact ⟨β,hβ,fun _ h => dβ ▸ (mem_inter.mp h).2⟩

theorem deck_len (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {w t : List ℕ} (ht : F t ∈ w.sublists.toFinset.image F) : t.length ≤ w.length := by
  obtain ⟨v,hv,e⟩ := mem_image.mp ht
  rw [← (get_iff.mp ((hf _ _).mp e)).1]
  exact (List.mem_sublists.mp (List.mem_toFinset.mp hv)).length_le

/-- A pattern in a pattern of v is again a pattern of v. -/
theorem compose_deck {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {w u v : List ℕ} (p : F w ∈ v.sublists.toFinset.image F) (q : F u ∈ w.sublists.toFinset.image F) :
    F u ∈ v.sublists.toFinset.image F := by
  obtain ⟨x,hx,e⟩ := mem_image.mp p
  obtain ⟨a,ha,eu⟩ := mem_image.mp q
  have sub := List.mem_sublists.mp (List.mem_toFinset.mp ha)
  have sub' := List.mem_sublists.mp (List.mem_toFinset.mp hx)
  obtain ⟨len,cmp⟩ := get_iff.mp ((hf _ _).mp e.symm)
  let f := fun n => x.getD (w.idxOf n) 0
  have idx (b : ℕ) (h : b ∈ w) : w.idxOf b < w.length := List.idxOf_lt_length_iff.mpr h
  have get (b : ℕ) (h : b ∈ w) : w.getD (w.idxOf b) 0 = b := by
    rw [List.getD_eq_getElem _ _ (idx b h)]
    exact List.idxOf_get _
  have same : w.map f = x := by
    apply List.ext_getElem
    · simpa using len
    intro i hi hi'
    have hiw : i < w.length := by simpa using hi
    rw [List.getElem_map,← List.getD_eq_getElem x 0 hi']
    have h := List.getElem_mem (l:=w) hiw
    have e₁ := cmp _ _ (idx _ h) hiw
    have e₂ := cmp _ _ hiw (idx _ h)
    rw [get _ h,List.getD_eq_getElem _ _ hiw] at e₁ e₂
    unfold f
    exact le_antisymm (not_lt.mp (mt e₂.mpr (lt_irrefl _))) (not_lt.mp (mt e₁.mpr (lt_irrefl _)))
  have sub2 := sub.map f
  rw [same] at sub2
  have eq : F a = F (a.map f) := by
    apply (hf _ _).mpr
    apply get_iff.mpr
    refine ⟨(List.length_map f).symm,?_⟩
    intro i j hi hj
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (show i < (a.map f).length by simpa using hi),
      List.getD_eq_getElem _ _ (show j < (a.map f).length by simpa using hj),
      List.getElem_map,List.getElem_map]
    have hi' : a[i] ∈ w := sub.subset (List.getElem_mem _)
    have hj' : a[j] ∈ w := sub.subset (List.getElem_mem _)
    have e' := cmp _ _ (idx _ hi') (idx _ hj')
    rw [get _ hi',get _ hj'] at e'
    exact e'
  rw [← eu,eq]
  exact in_deck F (sub2.trans sub')

theorem finite_witness (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {s t : ℕ} {α β z v : List ℕ}
    (hs : α.length = s) (ht : β.length = t)
    (cert : ∀ V : Finset (List ℕ × ℕ),
    (∀ p ∈ V,
      let w := p.1
      let i := p.2
      let d := w.take i ++ w.length :: w.drop i
      w.length ≤ s+t ∧ w.Perm (List.range w.length) ∧ i ≤ w.length ∧
      (∃ u, u.Sublist α ∧ SamePattern u (w.take i)) ∧
      (∃ u, u.Sublist β ∧ SamePattern u (w.drop i)) ∧
      (∀ u, u.Sublist z → ¬ SamePattern u d) ∧
      (∀ q ∈ V, ∀ u, u.Sublist q.1 → ¬ SamePattern u d)) → V.card ≤ 2^(s+t)) :
    ∃ U : Finset (List ℕ), U.card ≤ 2^(s+t) ∧
      ∀ (a b : List ℕ) (m : ℕ), (a++m::b).Nodup → (∀ x ∈ a++b, x < m) →
        F a ∈ α.sublists.toFinset.image F → F b ∈ β.sublists.toFinset.image F →
        F (a++b) ∈ v.sublists.toFinset.image F → F (a++m::b) ∉ v.sublists.toFinset.image F →
        F (a++m::b) ∉ z.sublists.toFinset.image F → F (a++m::b) ∈ U := by
  let peak := fun p : List ℕ × ℕ => F (p.1.take p.2 ++ p.1.length :: p.1.drop p.2)
  let allWords := (Finset.range (s+t+1)).biUnion fun n =>
    (List.range n).permutations.toFinset ×ˢ Finset.range (n+1)
  let V := allWords.filter fun p =>
    F (p.1.take p.2) ∈ α.sublists.toFinset.image F ∧ F (p.1.drop p.2) ∈ β.sublists.toFinset.image F ∧ F p.1 ∈ v.sublists.toFinset.image F ∧
    peak p ∉ v.sublists.toFinset.image F ∧ peak p ∉ z.sublists.toFinset.image F
  have realizes {u w : List ℕ} (h : F u ∈ w.sublists.toFinset.image F) :
      ∃ y, y.Sublist w ∧ SamePattern y u := by
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    exact ⟨y,List.mem_sublists.mp (List.mem_toFinset.mp hy),(hf _ _).mp eq⟩
  have cap : V.card ≤ 2^(s+t) := by
    apply cert
    intro p hp w i d
    obtain ⟨hm,ha,hb,_,nv,nz⟩ := mem_filter.mp hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hm
    obtain ⟨hw,hi⟩ := mem_product.mp hp
    have perm : w.Perm (List.range n) := List.mem_permutations.mp (List.mem_toFinset.mp hw)
    have len : w.length = n := perm.length_eq.trans List.length_range
    have ii : i < n+1 := mem_range.mp hi
    have nn := mem_range.mp hn
    refine ⟨by omega,by rwa [len],by omega,realizes ha,realizes hb,?_,?_⟩
    · intro u hu eq
      apply nz
      exact mem_image.mpr ⟨u,List.mem_toFinset.mpr (List.mem_sublists.mpr hu),(hf _ _).mpr eq⟩
    · intro q hq u hu eq
      have sub : F q.1 ∈ v.sublists.toFinset.image F := (mem_filter.mp hq).2.2.2.1
      apply nv
      exact compose_deck hf sub (mem_image.mpr
        ⟨u,List.mem_toFinset.mpr (List.mem_sublists.mpr hu),(hf _ _).mpr eq⟩)
  refine ⟨V.image peak,card_image_le.trans cap,?_⟩
  intro a b m nd lo ha hb hv nv nz
  let n := (a++b).length
  obtain ⟨f,p,h⟩ := renumber hf (nd.sublist ((List.Sublist.refl (a++b)).middle m))
  let w := (a++b).map f
  have ha' : F a = F (w.take a.length) := by
    rw [h a (List.sublist_append_left a b)]
    simp [w]
  have hb' : F b = F (w.drop a.length) := by
    rw [h b (List.sublist_append_right a b)]
    simp [w]
  have small : ∀ x ∈ w.take a.length ++ w.drop a.length, x < n := by
    rw [List.take_append_drop]
    exact fun x hx => List.mem_range.mp (p.mem_iff.mp hx)
  have pk : F (a++m::b) = F (w.take a.length ++ n::w.drop a.length) := by
    apply (peak_key hf lo small).mpr
    rw [List.take_append_drop, h _ (List.Sublist.refl _)]
    simp [w]
  have len : n = a.length + b.length := List.length_append
  have hn := Nat.add_le_add (deck_len hf ha) (deck_len hf hb)
  have wn : w.length = n := List.length_map _
  have e : peak (w,a.length) = F (a++m::b) := by
    change F (w.take a.length ++ w.length :: w.drop a.length) = _
    rw [wn,← pk]
  refine mem_image.mpr ⟨(w,a.length),mem_filter.mpr ⟨?_,?_⟩,e⟩
  · exact mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),mem_product.mpr
      ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr p),mem_range.mpr (show a.length < n+1 by omega)⟩⟩
  · have ew : F (a++b) = F w := h _ (List.Sublist.refl _)
    exact ⟨ha' ▸ ha,hb' ▸ hb,ew ▸ hv,by rw [e]; exact nv,by rw [e]; exact nz⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a371823_R2_H2_R2_H2_R1.H1 := by
  intro rows tab wide F hf m hm A B l r eq cut positive P T E K J L Q C R M U I H many
  obtain ⟨apos,bpos,lpos,rpos,diff,_⟩ := positive
  by_cases big : 11 ≤ (l++r).length - Nat.dist l.length A.length
  · exact wide F hf m hm A B l r eq cut ⟨apos,bpos,lpos,rpos,diff,big⟩ many
  have perm := row_perm m
  rw [eq] at perm
  have old : (A++m::B).Nodup := perm.2.1
  have nd := old.sublist ((List.Sublist.refl (A++B)).middle m)
  have notA : m ∉ A := fun h => (List.nodup_append.mp old).2.2 _ h _ List.mem_cons_self rfl
  have notB : m ∉ B := (List.nodup_cons.mp (List.nodup_append.mp old).2.1).1
  have low : ∀ x ∈ A++B, x < m := by
    intro x hx
    have hy := ((List.Sublist.refl (A++B)).middle m).subset hx
    apply lt_of_le_of_ne (perm.2.2 x hy).2
    rintro rfl
    exact (List.mem_append.mp hx).elim notA notB
  have len := congrArg List.length cut
  have size := perm.1
  simp only [List.length_append,List.length_cons] at len size
  have w : (l++r).length - Nat.dist l.length A.length =
      min A.length l.length + min B.length r.length := by
    rw [List.length_append,Nat.dist]
    omega
  rw [w] at big ⊢
  have more : 33 < m := by
    by_contra bad
    have pos : (row m).idxOf m = A.length := by
      rw [eq,List.idxOf_append_of_notMem notA,List.idxOf_cons_self,Nat.add_zero]
    have mid : (row m).idxOf m = 12 := by
      rcases (show m=32 ∨ m=33 by omega) with h|h
      · rw [h,rows.1]; decide
      · rw [h,rows.2]; decide
    omega
  have nd' : (l++r).Nodup := cut ▸ nd
  obtain ⟨α,hα,dα⟩ := shorter_deck hf (List.nodup_append.mp nd).1 (List.nodup_append.mp nd').1
  obtain ⟨β,hβ,dβ⟩ := shorter_deck hf (List.nodup_append.mp nd).2.1 (List.nodup_append.mp nd').2.1
  obtain ⟨j,hj,apply_cover⟩ := interval_transfer hf (by decide : 1 ≤ 33) more eq cut nd low
  have rot : ∃ i < 33, (row 33).rotate j = (row 33).rotate i := by
    rcases hj.eq_or_lt with h|h
    · exact ⟨0,by decide,by rw [h,List.rotate_length,List.rotate_zero]⟩
    · rw [(row_perm 33).1] at h
      exact ⟨j,h,rfl⟩
  obtain ⟨i,hi,ri⟩ := rot
  have al := (List.mem_permutations.mp hα).length_eq.trans List.length_range
  have bl := (List.mem_permutations.mp hβ).length_eq.trans List.length_range
  have cert := tab (min A.length l.length) (min B.length r.length)
    (by omega) (by omega) (by omega) i hi α hα β hβ
  rw [ri,rows.2] at apply_cover
  obtain ⟨u,cap,inc⟩ := finite_witness (v:=A++B) hf al bl cert
  have count : C.card ≤ u.card := by
    apply apply_cover
    intro a b h lo ha hb
    exact inc a b m h lo (dα ha) (dβ hb)
  exact (card_le_card sdiff_subset).trans (count.trans cap)

end OMA.R_oeis_a371823_R2_H2_R2_H2_R1_H1_R1

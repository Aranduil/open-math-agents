import OMAReductions.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://arxiv.org/abs/2509.02841v3
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421046

/-!
The one-vertex contraction rule with an adjacent-matching constraint.

Let S be the union of the two sites. A is the site adjacent to the
distinguishing vertex t. E has no such links. Without a distinguishing
vertex, choose t inside S so that extra links do nothing. Fix the
colours outside S and the set of colours on S. The sorted assignment d
is canonical. The old assignments are indexed by the subsets D of
the palette on S with exactly |A| colours.

Choose a pivot p. If t repeats a colour of S, take that colour.
Otherwise, if the matching condition has to be repaired, take the
colour forced by one failed pair. In the remaining cases choose at
the threshold for an inversion with t.

The branch is determined by membership of p in D. Erasing p leaves
a subset of |S|-1 ordered positions. Its shuffle inversions plus
|A| in the branch omitting p give a shift independent of d.
The subsets, with these shifts, are the common list of copies in H1.

The map is a bijection for ordinary colourings. Every matched input
maps to a matched output. No particular matching is counted as part
of a colouring.
-/

open Finset
open scoped Classical
noncomputable section
namespace SiteShift

/-! ### Ordered fillings and permutations -/

section
variable {α β : Type} [LinearOrder α] [LinearOrder β]
def line (S : Finset α) (T : Finset β) (h : S.card = T.card) : S ≃o T :=
  (S.orderIsoOfFin h).symm.trans (T.orderIsoOfFin rfl)

theorem mono_unique (S : Finset α) (f g : α → β)
    (hf : StrictMonoOn f S) (hg : StrictMonoOn g S)
    (h : S.image f = S.image g) : ∀ i ∈ S, f i = g i := by
  let T := S.image f
  have lift (u : α → β) (hm : StrictMonoOn u S) (ht : S.image u = T) :
      ∃ e : S ≃o T, ∀ i : S, (e i).val = u i := by
    let l : S → T := fun i =>
      ⟨u i, show u i ∈ T from ht ▸ mem_image_of_mem u i.property⟩
    have hl : StrictMono l := fun i j h => hm i.property j.property h
    have hs : Function.Surjective l := by
      intro j
      obtain ⟨i,hi,eq⟩ := mem_image.mp (show j.val ∈ S.image u by rw [ht]; exact j.property)
      exact ⟨⟨i,hi⟩,Subtype.ext eq⟩
    exact ⟨hl.orderIsoOfSurjective l hs,fun _ => rfl⟩
  obtain ⟨e,he⟩ := lift f hf rfl
  obtain ⟨b,hb⟩ := lift g hg h.symm
  have eq := Subsingleton.elim e b
  intro i hi
  exact (he ⟨i,hi⟩).symm.trans ((congrArg (fun w : S ≃o T => (w ⟨i,hi⟩).val) eq).trans
    (hb ⟨i,hi⟩))

theorem fill (S : Finset α) (T : Finset β) (h : S.card = T.card) (fallback : α → β) :
    ∃ c : α → β, StrictMonoOn c S ∧ S.image c = T ∧ ∀ x ∉ S, c x = fallback x := by
  let e := line S T h
  let c := fun x => if hx : x ∈ S then (e ⟨x,hx⟩).val else fallback x
  have ev (x) (hx : x ∈ S) : c x = (e ⟨x,hx⟩).val := dif_pos hx
  refine ⟨c,?_,?_,fun _ hn => dif_neg hn⟩
  · intro i hi j hj hij
    rw [ev i hi,ev j hj]
    exact e.strictMono (show (⟨i,hi⟩ : S) < ⟨j,hj⟩ from hij)
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [ev i hi]
    exact (e ⟨i,hi⟩).property
  intro hz
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
  exact mem_image.mpr ⟨i,i.property,(ev _ i.property).trans (congrArg Subtype.val hi)⟩

theorem have_perm (S : Finset α) (f g : α → β) (hf : Set.InjOn f S)
    (hg : Set.InjOn g S) (h : S.image f = S.image g) (ho : ∀ i ∉ S, f i = g i) :
    ∃ σ : Equiv.Perm α, (∀ i, i ∈ S ↔ σ i ∈ S) ∧ (∀ i ∉ S, σ i = i) ∧
      ∀ i, g (σ i) = f i := by
  have build (u : α → β) (hu : Set.InjOn u S) (ht : S.image u = S.image g) :
      ∃ e : S ≃ S.image g, ∀ i : S, (e i).val = u i := by
    let l : S → S.image g := fun i => ⟨u i, by rw [← ht];exact mem_image_of_mem u i.property⟩
    have hl : Function.Injective l := by
      intro i j eq
      exact Subtype.ext (hu i.property j.property (congrArg Subtype.val eq))
    have hs : Function.Surjective l := by
      intro j
      obtain ⟨i,hi,eq⟩ := mem_image.mp (show j.val ∈ S.image u by rw [ht]; exact j.property)
      exact ⟨⟨i,hi⟩,Subtype.ext eq⟩
    exact ⟨Equiv.ofBijective l ⟨hl,hs⟩,fun _ => rfl⟩
  obtain ⟨a,ha⟩ := build f hf h
  obtain ⟨b,hb⟩ := build g hg rfl
  let u := a.trans b.symm
  let σ : Equiv.Perm α := Equiv.Perm.ofSubtype (p := fun i => i ∈ S) u
  have onS (i) (hi : i ∈ S) : σ i = (u ⟨i,hi⟩).val :=
    Equiv.Perm.ofSubtype_apply_of_mem u hi
  have off (i) (hi : i ∉ S) : σ i = i := Equiv.Perm.ofSubtype_apply_of_not_mem u hi
  refine ⟨σ,fun i => ?_,off,fun i => ?_⟩
  · by_cases hi : i ∈ S
    · rw [onS i hi]
      exact iff_of_true hi (u ⟨i,hi⟩).property
    rw [off i hi]
  by_cases hi : i ∈ S
  · rw [onS i hi,← hb,← ha ⟨i,hi⟩]
    simp [u]
  rw [off i hi,ho i hi]
end

/-! ### Deleting a distinguished colour from a shuffle -/

section
variable {α β : Type} [LinearOrder α] [LinearOrder β]
def prior (rev : Bool) (x y : α) : Prop := if rev then y < x else x < y

def cross (rev : Bool) (S D : Finset α) : ℕ :=
  ∑ x ∈ D, ∑ y ∈ S \ D, if prior rev x y then 1 else 0

abbrev Split (S : Finset α) (s : ℕ) := {D : Finset α // D ⊆ S ∧ D.card = s}

abbrev Slot (r s : ℕ) := {j : Bool × Finset ℕ // j.2 ⊆ range r ∧
  j.2.card + (if j.1 then 1 else 0) = s}

def delay {r s : ℕ} (rev : Bool) (j : Slot r s) : ℕ :=
  cross rev (range r) j.val.2 + if j.val.1 then 0 else s

lemma cross_image (rev : Bool) (S D : Finset α) (f : α → β)
    (hf : StrictMonoOn f S) (hd : D ⊆ S) :
    cross rev (S.image f) (D.image f) = cross rev S D := by
  have sub : (S.image f) \ (D.image f) = (S \ D).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun h => hn (mem_image_of_mem f h)⟩,rfl⟩
    intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_image_of_mem f hx,fun h => ?_⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact hn ((hf.injOn (hd hy) hx he) ▸ hy)
  unfold cross
  rw [sub,sum_image (hf.injOn.mono (show (D : Set α) ⊆ S from hd))]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_image (hf.injOn.mono (show ((S \ D : Finset α) : Set α) ⊆ S from
    fun _ h => (mem_sdiff.mp h).1))]
  refine sum_congr rfl fun y hy => ?_
  have h1 := hf.lt_iff_lt (hd hx) (mem_sdiff.mp hy).1
  have h2 := hf.lt_iff_lt (mem_sdiff.mp hy).1 (hd hx)
  simp only [prior,h1,h2]
  split <;> simp_all only

theorem distribute (S : Finset α) (p : α) (hp : p ∈ S)
    (r s : ℕ) (hr : (S.erase p).card = r) (rev : Bool) :
    ∃ e : Slot r s ≃ Split S s, ∀ j, (p ∈ (e j).val ↔ j.val.1 = true) ∧
      cross rev (S.erase p) ((e j).val.erase p) = cross rev (range r) j.val.2 := by
  obtain ⟨b,hb,im,_⟩ := fill (range r) (S.erase p)
    ((card_range r).trans hr.symm) (fun _ => p)
  have miss (j : Slot r s) : j.val.2.image b ⊆ S.erase p := by
    rw [← im]
    exact image_subset_image j.property.1
  have np (j : Slot r s) : p ∉ j.val.2.image b := fun h =>
    notMem_erase p S (miss j h)
  let f : Slot r s → Split S s := fun j =>
    ⟨if j.val.1 then insert p (j.val.2.image b) else j.val.2.image b,by
      have u := j.property.2
      have v : j.val.2.image b ⊆ S := (miss j).trans (erase_subset _ _)
      have card := card_image_iff.mpr (hb.injOn.mono (show (j.val.2 : Set ℕ) ⊆ range r from
        j.property.1))
      split
      next h =>
        simp only [h,if_true] at u
        exact ⟨insert_subset hp v,by rw [card_insert_of_notMem (np j),card,u]⟩
      next h =>
        simp only [h] at u
        exact ⟨v,card.trans u⟩⟩
  have yes (j) : p ∈ (f j).val ↔ j.val.1 = true := by
    by_cases h : j.val.1 = true <;> simp [f,h,np]
  have rest (j) : (f j).val.erase p = j.val.2.image b := by
    simp only [f]
    split <;> simp [np]
  have only (A B : Finset α) (pr : p ∈ A ↔ p ∈ B) (oth : A.erase p = B.erase p) :
      A = B := by
    ext i
    by_cases h : i = p
    · exact h ▸ pr
    have := Finset.ext_iff.mp oth i
    simpa [h] using this
  have inject : Function.Injective f := by
    intro j k eq
    have same : j.val.1 = k.val.1 := by
      have := (yes j).symm.trans (eq.symm ▸ yes k : p ∈ (f j).val ↔ k.val.1 = true)
      exact Bool.eq_iff_iff.mpr this
    have imgs : j.val.2.image b = k.val.2.image b := by rw [← rest,← rest,eq]
    have sub (l m : Slot r s) (h : l.val.2.image b = m.val.2.image b) : l.val.2 ⊆ m.val.2 := by
      intro i hi
      have hi' := mem_image_of_mem b hi
      rw [h] at hi'
      obtain ⟨v,hv,he⟩ := mem_image.mp hi'
      exact (hb.injOn (m.property.1 hv) (l.property.1 hi) he) ▸ hv
    exact Subtype.ext (Prod.ext same (Subset.antisymm (sub _ _ imgs) (sub _ _ imgs.symm)))
  have surject : Function.Surjective f := by
    intro d
    let D := (range r).filter (fun i => b i ∈ d.val)
    have hD : D ⊆ range r := filter_subset _ _
    have imageD : D.image b = d.val.erase p := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        obtain ⟨hi,hd⟩ := mem_filter.mp hi
        have := mem_image_of_mem b hi
        rw [im] at this
        exact mem_erase.mpr ⟨(mem_erase.mp this).1,hd⟩
      intro hz
      have hz' := erase_subset_erase p d.property.1 hz
      rw [← im] at hz'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(mem_erase.mp hz).2⟩,rfl⟩
    have card : D.card = (d.val.erase p).card := by
      rw [← imageD,card_image_iff.mpr (hb.injOn.mono (show (D : Set ℕ) ⊆ range r from hD))]
    let j : Slot r s := ⟨(decide (p ∈ d.val),D),hD,by
      change D.card + (if decide (p ∈ d.val) then 1 else 0) = s
      rw [card]; apply Eq.trans _ d.property.2
      by_cases h : p ∈ d.val
      · simpa [h] using card_erase_add_one h
      simp [h]⟩
    refine ⟨j,Subtype.ext (only _ _ ?_ ((rest j).trans imageD))⟩
    rw [yes]; simp [j]
  refine ⟨Equiv.ofBijective f ⟨inject,surject⟩,fun j => ⟨yes j,?_⟩⟩
  change cross rev (S.erase p) ((f j).val.erase p) = _
  rw [rest,← im,cross_image rev _ _ _ hb j.property.1]
end

/-! ### Accounting for inversions at the deleted colour -/

section
variable {α : Type} [LinearOrder α]
theorem complement (rev : Bool) (x y : α) (h : x ≠ y) :
    (if prior rev x y then 1 else 0 : ℕ) + (if prior rev y x then 1 else 0) = 1 := by
  rcases h.lt_or_gt with h|h <;> cases rev <;> simp [prior,h,h.not_gt]

-- If the pivot is on the far side, each near colour contributes one
-- inversion with either the pivot or t. Otherwise the pairs with the
-- pivot pay exactly the missing edges to t.
theorem cut_energy (S D : Finset α) (sub : D ⊆ S) (p : α) (hp : p ∈ S)
    (rev : Bool) (h : α → ℕ)
    (step : ∀ i ∈ S, i ≠ p → h i = if prior rev p i then 1 else 0) :
    cross rev S D + (∑ i ∈ D, h i) =
      cross rev (S.erase p) (D.erase p) +
        (if p ∈ D then (∑ i ∈ S, h i) else D.card) := by
  unfold cross
  by_cases hd : p ∈ D
  · have dif : (S.erase p) \ (D.erase p) = S \ D := by
      ext i
      by_cases hi : i = p
      · subst i; simp [hd]
      simp [hi]
    have eq : (∑ i ∈ S \ D, if prior rev p i then 1 else 0 : ℕ) = ∑ i ∈ S \ D, h i := by
      refine sum_congr rfl fun i hi => (step i (mem_sdiff.mp hi).1 ?_).symm
      rintro rfl
      exact (mem_sdiff.mp hi).2 hd
    rw [dif,if_pos hd,← add_sum_erase D _ hd,eq,← sum_sdiff sub]
    omega
  have dif : (S.erase p) \ (D.erase p) = (S \ D).erase p := by
    ext i
    by_cases hi : i = p
    · subst i; simp
    simp [hi]
  rw [dif,if_neg hd,erase_eq_of_notMem hd,← sum_add_distrib,
    show D.card = ∑ _i ∈ D, (1 : ℕ) by simp,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have ne : i ≠ p := fun e => hd (e ▸ hi)
  rw [step i (sub hi) ne,← add_sum_erase (S \ D) _ (mem_sdiff.mpr ⟨hp,hd⟩)]
  have := complement rev i p ne
  omega

theorem distribute_energy (S : Finset α) (p : α) (hp : p ∈ S)
    (r s : ℕ) (hr : (S.erase p).card = r) (rev : Bool) (h : α → ℕ)
    (step : ∀ i ∈ S, i ≠ p → h i = if prior rev p i then 1 else 0) :
    ∃ e : Slot r s ≃ Split S s, ∀ j, (p ∈ (e j).val ↔ j.val.1 = true) ∧
      cross rev S (e j).val + (∑ i ∈ (e j).val, h i) =
        delay rev j + if j.val.1 then (∑ i ∈ S, h i) else 0 := by
  obtain ⟨e,he⟩ := distribute S p hp r s hr rev
  refine ⟨e,fun j => ⟨(he j).1,?_⟩⟩
  rw [cut_energy S _ (e j).property.1 p hp rev h step,(he j).2,(e j).property.2]
  simp only [delay,(he j).1]
  split <;> simp
end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### Colourings and transport along a clique of twins -/

abbrev Graph (V : Type) := V → V → Prop

def proper (E : Graph V) (c : V → Fin n) : Prop :=
  ∀ x y, x ≠ y ∧ E x y → c x ≠ c y

def pair (E : Graph V) (c : V → Fin n) (i j : Fin n) : Prop :=
  ∃ f : {x // c x = j} ↪ {x // c x = i}, ∀ x, x.val ≠ (f x).val ∧ E x.val (f x).val

def good (I : Finset (Fin n)) (E : Graph V) (c : V → Fin n) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val → pair E c i j

def ext (E : Graph V) (t : V) (B : Finset V) : Graph V :=
  fun x y => E x y ∨ x = t ∧ y ∈ B ∨ x ∈ B ∧ y = t

def mass (c : V → Fin n) := ∑ x, Finsupp.single (c x) (1 : ℕ)

def inv (E : Graph V) (c : V → Fin n) : ℕ :=
  ∑ x, ∑ y, if x < y ∧ (x ≠ y ∧ E x y) ∧ c y < c x then 1 else 0

def same (S : Finset V) (c d : V → Fin n) : Prop :=
  S.image c = S.image d ∧ ∀ x ∉ S, c x = d x

structure Block (S : Finset V) (E : Graph V) : Prop where
  sym : ∀ x y, E x y → E y x
  full : ∀ x ∈ S, ∀ y ∈ S, E x y
  twin : ∀ x ∈ S, ∀ y ∈ S, ∀ z, E x z ↔ E y z
  interval : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∉ S, x < z ↔ y < z

variable {E : Graph V} {c d : V → Fin n} {S A : Finset V} {t : V}

omit [LinearOrder V] [Fintype V] in
theorem proper.weaken {F : Graph V} (hc : proper E c) (h : ∀ x y, F x y → E x y) :
    proper F c :=
  fun x y ⟨ne,he⟩ => hc x y ⟨ne,h x y he⟩

omit [LinearOrder V] [Fintype V] in
theorem proper.base (hc : proper (ext E t A) c) : proper E c :=
  hc.weaken (fun _ _ h => .inl h)

omit [Fintype V] in
theorem proper.inj (hc : proper E c) (b : Block S E) : Set.InjOn c S :=
  fun x hx y hy eq => by_contra fun ne => hc x y ⟨ne,b.full x hx y hy⟩ eq

omit [LinearOrder V] [Fintype V] in
theorem proper.add_edges (hc : proper E c) (h : c t ∉ A.image c) : proper (ext E t A) c := by
  intro x y he
  rcases he with ⟨ne,hxy|⟨rfl,hy⟩|⟨hx,rfl⟩⟩
  · exact hc _ _ ⟨ne,hxy⟩
  · exact fun e => h (mem_image.mpr ⟨y,hy,e.symm⟩)
  exact fun e => h (mem_image.mpr ⟨x,hx,e⟩)

omit [LinearOrder V] [Fintype V] in
theorem good.strengthen {F : Graph V} {I} (hc : good I E c) (h : ∀ x y, E x y → F x y) :
    good I F c := by
  intro i hi j hj eq
  obtain ⟨f,hf⟩ := hc i hi j hj eq
  exact ⟨f,fun x => ⟨(hf x).1,h _ _ (hf x).2⟩⟩

omit [LinearOrder V] [Fintype V] in
theorem same.symm (h : same S c d) : same S d c :=
  ⟨h.1.symm,fun x hx => (h.2 x hx).symm⟩

omit [LinearOrder V] [Fintype V] in
theorem same.trans {g : V → Fin n} (h : same S c d) (k : same S d g) : same S c g :=
  ⟨h.1.trans k.1,fun x hx => (h.2 x hx).trans (k.2 x hx)⟩

omit [Fintype V] in
theorem same.unique (h : same S c d) (a : StrictMonoOn c S) (b : StrictMonoOn d S) :
    c = d := by
  funext x
  by_cases hx : x ∈ S
  · exact mono_unique S _ _ a b h.1 x hx
  exact h.2 x hx

omit [Fintype V] in
theorem Block.expanded (b : Block S E) (t : V) (ht : t ∉ S) : Block S (ext E t S) where
  sym x y h := by
    rcases h with h|⟨h1,h2⟩|⟨h1,h2⟩
    · exact .inl (b.sym x y h)
    · exact .inr (.inr ⟨h2,h1⟩)
    exact .inr (.inl ⟨h2,h1⟩)
  full x hx y hy := .inl (b.full x hx y hy)
  twin x hx y hy z := by
    have xi : x ≠ t := fun h => ht (h ▸ hx)
    have yi : y ≠ t := fun h => ht (h ▸ hy)
    simp only [ext,xi,yi,hx,hy,b.twin x hx y hy z]
  interval := b.interval

omit [Fintype V] in
theorem Block.permute (b : Block S E) (σ : Equiv.Perm V)
    (hin : ∀ i, i ∈ S ↔ σ i ∈ S) (hout : ∀ i ∉ S, σ i = i) (x y : V) :
    E x y ↔ E (σ x) (σ y) := by
  have move (i j) : E i j ↔ E (σ i) j := by
    by_cases h : i ∈ S
    · exact b.twin i h (σ i) ((hin i).mp h) j
    rw [hout i h]
  rw [move x y,show E (σ x) y ↔ E y (σ x) from ⟨b.sym _ _,b.sym _ _⟩,move y (σ x)]
  exact ⟨b.sym _ _,b.sym _ _⟩

omit [LinearOrder V] [Fintype V] in
theorem pair.relabel {i j : Fin n} (p : pair E c i j)
    (σ : Equiv.Perm V) (hc : ∀ x, d (σ x) = c x)
    (he : ∀ x y, E x y ↔ E (σ x) (σ y)) : pair E d i j := by
  let u := fun a => (⟨fun x => ⟨σ x.val,(hc x.val).trans x.property⟩,
    fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h))⟩ :
    {x // c x = a} ↪ {x // d x = a})
  let v : {x // d x = j} ↪ {x // c x = j} :=
    ⟨fun x => ⟨σ.symm x.val,by rw [← hc,σ.apply_symm_apply]; exact x.property⟩,
      fun _ _ h => Subtype.ext (σ.symm.injective (congrArg Subtype.val h))⟩
  obtain ⟨f,hf⟩ := p
  refine ⟨(v.trans f).trans (u i),fun x => ?_⟩
  change x.val ≠ σ (f (v x)).val ∧ E x.val (σ (f (v x)).val)
  have eq : σ (v x).val = x.val := σ.apply_symm_apply _
  exact ⟨fun h => (hf (v x)).1 (σ.injective (eq.trans h)),by
    have e := (he _ _).mp (hf (v x)).2
    rw [eq] at e
    exact e⟩

theorem same.transport (h : same S c d) (b : Block S E) (cc : proper E c)
    (di : Set.InjOn d S) :
    proper E d ∧ mass c = mass d ∧
    (∀ i j, pair E c i j → pair E d i j) ∧
    (∀ I, good I E c → good I E d) := by
  obtain ⟨σ,hin,hout,hc⟩ := have_perm S c d (cc.inj b) di h.1 h.2
  have he := b.permute σ hin hout
  have hp (i j) (p : pair E c i j) := p.relabel σ hc he
  refine ⟨?_,?_,hp,fun I H i hi j hj ij => hp _ _ (H i hi j hj ij)⟩
  · intro x y hxy
    obtain ⟨u,rfl⟩ := σ.surjective x
    obtain ⟨v,rfl⟩ := σ.surjective y
    rw [hc,hc]
    exact cc u v ⟨fun e => hxy.1 (congrArg σ e),(he u v).mpr hxy.2⟩
  unfold mass
  exact Fintype.sum_equiv σ _ _ fun i => by rw [hc]

end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### Repeated colours and indispensable edges -/

variable {E : Graph V} {c d : V → Fin n} {S A : Finset V} {t : V} {I : Finset (Fin n)}

omit [Fintype V] in
theorem Block.forced (b : Block S E) (hc : proper E c) {u v w : V}
    (hu : u ∈ S) (hv : v ∈ S) (he : E v w) (h : c u = c w) : u = w :=
  by_contra fun ne => hc u w ⟨ne,(b.twin _ hv _ hu _).mp he⟩ h

-- A repeated colour at t. An upper t cannot take the only available
-- neighbour of the copy in the block. A lower t can be replaced by it.
omit [Fintype V] in
theorem repeated (b : Block S E) (sub : A ⊆ S) (ht : t ∉ S)
    (hc : proper (ext E t A) c) (rep : c t ∈ S.image c) (hm : good I (ext E t A) c) :
    good I E c := by
  obtain ⟨p,hp,hpt⟩ := mem_image.mp rep
  have ne : p ≠ t := fun h => ht (h ▸ hp)
  have no : p ∉ A := fun h => hc p t ⟨ne,.inr (.inr ⟨h,rfl⟩)⟩ hpt
  intro i hi j hj con
  obtain ⟨f,hf⟩ := hm i hi j hj con
  let U := {x // c x = j}
  let W := {x // c x = i}
  have ok (x : U) : E x.val (f x).val ∨ x.val ∈ A ∧ (f x).val = t := by
    rcases (hf x).2 with h|⟨xt,hy⟩|h
    · exact .inl h
    · have hpj := hpt.trans ((congrArg c xt.symm).trans x.property)
      let y : U := ⟨p,hpj⟩
      have py : E p (f y).val := by
        rcases (hf y).2 with h|h|h
        · exact h
        · exact (ne h.1).elim
        exact (no h.1).elim
      have xy : x = y := f.injective (Subtype.ext
        (b.forced hc.base (sub hy) hp py ((f x).property.trans (f y).property.symm)))
      exact (ne ((congrArg Subtype.val xy.symm).trans xt)).elim
    exact .inr h
  have avoid (x : U) (h : ¬ E x.val (f x).val) : x.val ∈ S ∧ c p = i := by
    obtain ⟨hx,he⟩ := (ok x).resolve_left h
    exact ⟨sub hx,hpt.trans ((congrArg c he.symm).trans (f x).property)⟩
  let g : U → W := fun x => if h : E x.val (f x).val then f x else ⟨p,(avoid x h).2⟩
  have hits (x : U) : E x.val (g x).val := by
    unfold g
    split
    · assumption
    next h => exact b.full x.val (avoid x h).1 p hp
  have unique (x y : U) (h : g x = g y) (hn : ¬ E x.val (f x).val) : x = y := by
    have ep : (g y).val = p := by rw [← h];simp [g,hn]
    have ey := b.sym _ _ (hits y)
    rw [ep] at ey
    exact Subtype.ext (b.forced hc.base (avoid x hn).1 hp ey (x.property.trans y.property.symm))
  have inj : Function.Injective g := by
    intro x y heq
    by_cases hx : E x.val (f x).val
    · by_cases hy : E y.val (f y).val
      · exact f.injective (by simpa only [g,dif_pos hx,dif_pos hy] using heq)
      exact (unique y x heq.symm hy).symm
    exact unique x y heq hx
  refine ⟨⟨g,inj⟩,fun x => ⟨?_,hits x⟩⟩
  change x.val ≠ (g x).val
  intro heq
  have ij := (g x).property.symm.trans ((congrArg c heq.symm).trans x.property)
  omega

omit [LinearOrder V] [Fintype V] in
theorem critical {i j : Fin n} (h : pair (ext E t A) c i j) (hn : ¬ pair E c i j) :
    (c t = j ∧ i ∈ A.image c) ∨ (c t = i ∧ j ∈ A.image c) := by
  obtain ⟨f,hf⟩ := h
  by_contra bad
  refine hn ⟨f,fun x => ⟨(hf x).1,?_⟩⟩
  rcases (hf x).2 with h|⟨hx,hy⟩|⟨hx,hy⟩
  · exact h
  · exact (bad (.inl ⟨hx ▸ x.property,mem_image.mpr ⟨_,hy,(f x).property⟩⟩)).elim
  exact (bad (.inr ⟨hy ▸ (f x).property,mem_image.mpr ⟨_,hx,x.property⟩⟩)).elim

end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### Selection of the pivot in every fibre -/

variable {E : Graph V} {c d : V → Fin n} {S A : Finset V} {t : V} {I : Finset (Fin n)}

def boost (rev : Bool) (S : Finset V) (t : V) (c : V → Fin n) (i : Fin n) : ℕ :=
  if t ∈ S then 0 else if prior rev (c t) i then 1 else 0

def middle (rev : Bool) (S : Finset V) (t : V) (c : V → Fin n) (p : Fin n) : Prop :=
  p ∈ S.image c ∧ ∀ i ∈ S.image c, i ≠ p →
    boost rev S t c i = if prior rev p i then 1 else 0

omit [Fintype V] in
theorem fallback (hs : S.Nonempty) (t : V) (c : V → Fin n) (rev : Bool) :
    ∃ p, middle rev S t c p := by
  let T := S.image c
  have hn : T.Nonempty := hs.image c
  obtain ⟨a,ha,ma⟩ := exists_max_image T id hn
  obtain ⟨b,hb,mb⟩ := exists_min_image T id hn
  by_cases ht : t ∈ S
  · cases rev
    · refine ⟨a,ha,fun i hi _ => ?_⟩
      simp [boost,ht,prior,not_lt_of_ge (show i ≤ a from ma i hi)]
    refine ⟨b,hb,fun i hi _ => ?_⟩
    simp [boost,ht,prior,not_lt_of_ge (show b ≤ i from mb i hi)]
  by_cases hu : (T.filter fun i => c t ≤ i).Nonempty
  · obtain ⟨p,hp,mp⟩ := exists_min_image _ id hu
    obtain ⟨hpt,hp⟩ := mem_filter.mp hp
    refine ⟨p,hpt,fun i hi ne => ?_⟩
    by_cases h : c t ≤ i
    · have hpi : p ≤ i := mp i (mem_filter.mpr ⟨hi,h⟩)
      have := lt_of_le_of_ne hpi (Ne.symm ne)
      cases rev <;> simp [boost,prior,ht,this,hp.trans_lt this,this.not_gt,not_lt_of_ge h]
    have := lt_of_not_ge h
    cases rev <;> simp [boost,prior,ht,this,this.trans_le hp,this.not_gt,(this.trans_le hp).not_gt]
  refine ⟨a,ha,fun i hi ne => ?_⟩
  have hia := lt_of_le_of_ne (show i ≤ a from ma i hi) ne
  have hit : i < c t := lt_of_not_ge fun h => hu ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  cases rev <;> simp [boost,prior,ht,hia,hit,hia.not_gt,hit.not_gt]

omit [Fintype V] in
theorem close_middle (rev : Bool) (ht : t ∉ S) (no : d t ∉ S.image d)
    (p : Fin n) (hp : p ∈ S.image d)
    (near : p.val + 1 = (d t).val ∨ (d t).val + 1 = p.val) :
    middle rev S t d p := by
  refine ⟨hp,fun i hi ne => ?_⟩
  have h : i ≠ d t := fun h => no (h ▸ hi)
  have e : prior rev (d t) i ↔ prior rev p i := by
    cases rev <;> simp [prior] <;> omega
  simp only [boost,if_neg ht,e]

theorem needed (b : Block S E) (sub : A ⊆ S) (ht : t ∉ S)
    (hd : proper E d) (no : d t ∉ S.image d) (hs : S.Nonempty)
    (rev : Bool) (I : Finset (Fin n)) :
    ∃ p, middle rev S t d p ∧ ∀ c, same S c d → proper (ext E t A) c →
      good I (ext E t A) c → p ∈ A.image c ∨ good I E d := by
  by_cases h : good I E d ∨ ¬∃ c, same S c d ∧ proper (ext E t A) c ∧ good I (ext E t A) c
  · obtain ⟨p,hp⟩ := fallback hs t d rev
    exact ⟨p,hp,fun c h1 h2 h3 => .inr (h.resolve_right fun a => a ⟨c,h1,h2,h3⟩)⟩
  rw [not_or,not_not] at h
  obtain ⟨bad,c,hsame,hpr,hm⟩ := h
  unfold good at bad
  push Not at bad
  obtain ⟨i,hi,j,hj,hij,fail⟩ := bad
  have anyC (u : V → Fin n) (he : same S u d) (hp : proper (ext E t A) u)
      (hg : good I (ext E t A) u) :
      (d t = j ∧ i ∈ A.image u) ∨ (d t = i ∧ j ∈ A.image u) := by
    have hu := (he.transport b hp.base (hd.inj b)).2.2.1
    rw [← he.2 _ ht]
    exact critical (hg i hi j hj hij) fun h => fail (hu _ _ h)
  have ne : i ≠ j := by omega
  have inc : A.image c ⊆ S.image d := by rw [← hsame.1];exact image_subset_image sub
  rcases anyC c hsame hpr hm with ⟨e,h⟩|⟨e,h⟩
  · refine ⟨i,close_middle rev ht no i (inc h) (.inl (by rw [e,hij])),fun u he hp hg => ?_⟩
    exact .inl ((anyC u he hp hg).resolve_right (fun k => ne (k.1.symm.trans e))).2
  refine ⟨j,close_middle rev ht no j (inc h) (.inr (by rw [e,hij])),fun u he hp hg => ?_⟩
  exact .inl ((anyC u he hp hg).resolve_left (fun k => ne (e.symm.trans k.1))).2

theorem pivot (b : Block S E) (sub : A ⊆ S) (hs : S.Nonempty)
    (hd : proper E d) (t : V) (rev : Bool) (I : Finset (Fin n)) :
    ∃ p, middle rev S t d p ∧ ∀ c, same S c d → proper E c →
      (proper (ext E t A) c ↔ (p ∈ A.image c → proper (ext E t S) d)) ∧
      (proper (ext E t A) c → good I (ext E t A) c →
        if p ∈ A.image c then good I (ext E t S) d else good I E d) := by
  by_cases ht : t ∈ S
  · have eq (X : Finset V) (h : X ⊆ S) : ext E t X = E := by
      funext i j
      apply propext
      refine ⟨?_,fun a => .inl a⟩
      rintro (he|⟨rfl,hj⟩|⟨hi,rfl⟩)
      · exact he
      · exact b.full _ ht _ (h hj)
      exact b.full _ (h hi) _ ht
    rw [eq A sub,eq S Subset.rfl]
    obtain ⟨p,hp⟩ := fallback hs t d rev
    refine ⟨p,hp,fun c he hc => ⟨iff_of_true hc (fun _ => hd),fun _ h => ?_⟩⟩
    simpa only [ite_self] using (he.transport b hc (hd.inj b)).2.2.2 I h
  have rep (u : V → Fin n) (X) (he : same S u d) (inc : X ⊆ S)
      (h : proper (ext E t X) u) : d t ∉ X.image u := by
    rw [← he.2 t ht]
    intro hmem
    obtain ⟨v,hv,eq⟩ := mem_image.mp hmem
    exact h v t ⟨fun h => ht (h ▸ inc hv),.inr (.inr ⟨hv,rfl⟩)⟩ eq
  by_cases r : d t ∈ S.image d
  · have mid : middle rev S t d (d t) := ⟨r,fun i _ _ => by simp [boost,ht]⟩
    refine ⟨d t,mid,fun c he hc => ⟨⟨fun h m => (rep c A he sub h m).elim,?_⟩,?_⟩⟩
    · intro h
      apply hc.add_edges
      rw [he.2 _ ht]
      exact fun m => rep d S ⟨rfl,fun _ _ => rfl⟩ Subset.rfl (h m) r
    intro h pr
    rw [if_neg (rep c A he sub h)]
    have r' : c t ∈ S.image c := by rw [he.2 _ ht,he.1];exact r
    exact (he.transport b hc (hd.inj b)).2.2.2 I (repeated b sub ht h r' pr)
  obtain ⟨p,hp,need⟩ := needed b sub ht hd r hs rev I
  have dp := hd.add_edges r
  refine ⟨p,hp,fun c he hc => ?_⟩
  have cp : proper (ext E t A) c := by
    apply hc.add_edges
    rw [he.2 _ ht]
    exact fun h => r (he.1 ▸ image_subset_image sub h)
  refine ⟨iff_of_true cp (fun _ => dp),fun h pr => ?_⟩
  split
  · have inc (x y) : ext E t A x y → ext E t S x y := by
      rintro (a|⟨a,z⟩|⟨z,a⟩)
      · exact .inl a
      · exact .inr (.inl ⟨a,sub z⟩)
      exact .inr (.inr ⟨sub z,a⟩)
    have b' := b.expanded t ht
    exact (he.transport b' (hc.add_edges (by rw [he.2 _ ht,he.1]; exact r))
      (dp.inj b')).2.2.2 I (pr.strengthen inc)
  next hn => exact (need c he h pr).resolve_left hn

end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### Separating the inversions outside the block -/

variable {E : Graph V} {c d : V → Fin n} {S A : Finset V} {t : V} {I : Finset (Fin n)}

def inversion (E : Graph V) (c : V → Fin n) (x y : V) : ℕ :=
  if x < y ∧ (x ≠ y ∧ E x y) ∧ c y < c x then 1 else 0

def outside (S : Finset V) (E : Graph V) (c : V → Fin n) : ℕ :=
  ∑ x, ∑ y, if x ∈ S ∧ y ∈ S then 0 else inversion E c x y

theorem separate (E : Graph V) (S : Finset V) (c : V → Fin n) :
    inv E c = outside S E c + ∑ x ∈ S, ∑ y ∈ S, inversion E c x y := by
  have move (f : V → ℕ) : (∑ x ∈ S, f x) = ∑ x, if x ∈ S then f x else 0 := by
    rw [← sum_filter]
    simp
  unfold inv outside
  rw [move,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · rw [if_pos hx,move,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ S <;> simp [hx,hy,inversion]
  simp [hx,inversion]

theorem same.exterior (he : same S c d) (b : Block S E)
    (cc : proper E c) (cd : proper E d) :
    outside S E c = outside S E d := by
  obtain ⟨σ,hin,hout,hc⟩ := have_perm S c d (cc.inj b) (cd.inj b) he.1 he.2
  unfold outside
  refine Fintype.sum_equiv σ _ _ fun x => Fintype.sum_equiv σ _ _ fun y => ?_
  by_cases h : x ∈ S ∧ y ∈ S
  · rw [if_pos h,if_pos ⟨(hin x).mp h.1,(hin y).mp h.2⟩]
  have lt : x < y ↔ σ x < σ y := by
    by_cases hx : x ∈ S
    · have hy : y ∉ S := fun hy => h ⟨hx,hy⟩
      rw [hout y hy]
      exact b.interval _ hx _ ((hin x).mp hx) _ hy
    rw [hout x hx]
    by_cases hy : y ∈ S
    · have ne1 : x ≠ y := fun e => hx (e.symm ▸ hy)
      have ne2 : x ≠ σ y := fun e => hx (e.symm ▸ (hin y).mp hy)
      have := b.interval y hy _ ((hin y).mp hy) x hx
      rw [lt_iff_le_not_ge,lt_iff_le_not_ge]
      exact ⟨fun h => ⟨le_of_not_gt (fun e => h.2 ((this.mpr e).le)), fun h2 =>
        h.2 (this.mpr (lt_of_le_of_ne h2 ne2.symm)).le⟩,fun h =>
        ⟨le_of_not_gt (fun e => h.2 (this.mp e).le), fun h2 =>
        h.2 (this.mp (lt_of_le_of_ne h2 ne1.symm)).le⟩⟩
    rw [hout y hy]
  have adj := b.permute σ hin hout x y
  simp only [inversion,← hin,← lt,← adj,hc,ne_eq,σ.injective.eq_iff]

theorem sorted_inv (E : Graph V) (S : Finset V) (c : V → Fin n) (h : StrictMonoOn c S) :
    inv E c = outside S E c := by
  rw [separate E S c]
  refine Nat.add_eq_left.mpr (sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_)
  exact if_neg fun e => (h hx hy e.1).not_gt e.2.2

/-! ### Inversions inside a split block -/

-- A is the site adjacent to t. The Boolean is true when A is on the left.
def side (rev : Bool) (S A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ S \ A, if rev then x < y else y < x

def ordered (S A : Finset V) (c : V → Fin n) : Prop :=
  StrictMonoOn c A ∧ StrictMonoOn c (S \ A : Finset V)

omit [Fintype V] in
theorem inner (b : Block S E) (sub : A ⊆ S) (rev : Bool) (ha : side rev S A)
    (hc : proper E c) (h : ordered S A c) :
    (∑ x ∈ S, ∑ y ∈ S, inversion E c x y) = cross rev (S.image c) (A.image c) := by
  have hf : (S.image c) \ (A.image c) = (S \ A).image c := by
    ext z
    constructor
    · intro hz
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun h => hn (mem_image_of_mem c h)⟩,rfl⟩
    intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_image_of_mem c hx,fun h => ?_⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact hn ((hc.inj b (sub hy) hx he) ▸ hy)
  have no (X : Finset V) (hm : StrictMonoOn c X) (x) (hx : x ∈ X) :
      ∑ y ∈ X, inversion E c x y = 0 := by
    refine sum_eq_zero fun y hy => ?_
    exact if_neg fun e => (hm hx hy e.1).not_gt e.2.2
  have split : (∑ x ∈ S, ∑ y ∈ S, inversion E c x y) =
      ∑ x ∈ A, ∑ y ∈ S \ A, (inversion E c y x + inversion E c x y) := by
    rw [← sum_sdiff sub]
    have eq1 : (∑ x ∈ S \ A, ∑ y ∈ S, inversion E c x y) =
        ∑ x ∈ S \ A, ∑ y ∈ A, inversion E c x y := by
      exact sum_congr rfl fun x hx => by rw [← sum_sdiff sub,no _ h.2 _ hx,zero_add]
    have eq2 : (∑ x ∈ A, ∑ y ∈ S, inversion E c x y) =
        ∑ x ∈ A, ∑ y ∈ S \ A, inversion E c x y := by
      exact sum_congr rfl fun x hx => by rw [← sum_sdiff sub,no _ h.1 _ hx,add_zero]
    rw [eq1,eq2,sum_comm (s := S \ A)]
    simp only [sum_add_distrib]
  unfold cross
  rw [split,hf,sum_image h.1.injOn]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_image h.2.injOn]
  refine sum_congr rfl fun y hy => ?_
  have xy := b.full x (sub hx) y (mem_sdiff.mp hy).1
  have yx := b.sym _ _ xy
  have f := ha x hx y hy
  cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] at f
  · simp [inversion,f,f.ne,f.not_gt,prior,yx]
  simp [inversion,f,f.ne,f.not_gt,prior,xy]

end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### New edges incident with the distinguishing vertex -/

variable {E : Graph V} {c d : V → Fin n} {S A : Finset V} {t : V} {I : Finset (Fin n)}
variable {rev : Bool}

def apex (S : Finset V) (E : Graph V) (t : V) (rev : Bool) : Prop :=
  t ∉ S → ∀ v ∈ S, ¬ E t v ∧ (if rev then t < v else v < t)

theorem gain (b : Block S E) (sub : A ⊆ S) (ht : apex S E t rev)
    (hc : proper E c) :
    inv (ext E t A) c = inv E c + ∑ i ∈ A.image c, boost rev S t c i := by
  by_cases h : t ∈ S
  · have eq : ext E t A = E := by
      funext i j
      apply propext
      refine ⟨?_,fun a => .inl a⟩
      rintro (he|⟨rfl,hj⟩|⟨hi,rfl⟩)
      · exact he
      · exact b.full _ h _ (sub hj)
      exact b.full _ (sub hi) _ h
    simp [eq,boost,h]
  rw [sum_image ((hc.inj b).mono (show (A : Set V) ⊆ S from sub))]
  let w := fun x => if x ∈ A then boost rev S t c (c x) else 0
  have wt : (∑ x, w x) = ∑ x ∈ A, boost rev S t c (c x) := by
    unfold w
    rw [← sum_filter]
    simp
  have add (x y : V) :
      inversion (ext E t A) c x y = inversion E c x y +
        (if rev then (if t = x then w y else 0) else (if t = y then w x else 0)) := by
    by_cases tx : x = t
    · subst x
      by_cases hy : y ∈ A
      · obtain ⟨no,lt⟩ := ht h _ (sub hy)
        have ne : y ≠ t := fun e => h (e ▸ sub hy)
        cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] at lt
        · simp [inversion,lt.not_gt,lt.ne.symm]
        simp [inversion,lt,lt.ne,ext,no,hy,w,boost,h,prior]
      have nt : t ∉ A := fun ht => h (sub ht)
      simp [inversion,ext,hy,nt,w]
    by_cases ty : y = t
    · subst y
      by_cases hx : x ∈ A
      · obtain ⟨no,lt⟩ := ht h _ (sub hx)
        have no' : ¬ E x t := fun he => no (b.sym _ _ he)
        cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] at lt
        · simp [inversion,lt,lt.ne,ext,no',hx,w,boost,h,prior]
        simp [inversion,lt.not_gt,Ne.symm tx]
      simp [inversion,ext,hx,tx,Ne.symm tx,w]
    simp [inversion,ext,tx,ty,Ne.symm tx,Ne.symm ty]
  change (∑ x, ∑ y, inversion (ext E t A) c x y) =
    (∑ x, ∑ y, inversion E c x y) + _
  simp only [add,sum_add_distrib]
  rw [← wt]
  congr 1
  cases rev
  · simp
  simp only [if_true]
  rw [sum_comm]
  simp

theorem combined (b : Block S E) (sub : A ⊆ S) (ht : apex S E t rev)
    (hc : proper E c) (hd : proper E d) (he : same S c d) (ord : StrictMonoOn d S)
    (ha : side rev S A) (hs : ordered S A c) :
    inv (ext E t A) c = inv E d +
      (cross rev (S.image d) (A.image c) + ∑ i ∈ A.image c, boost rev S t d i) := by
  have eq : boost rev S t c = boost rev S t d := by
    by_cases h : t ∈ S
    · funext i; simp [boost,h]
    funext i; simp [boost,he.2 t h]
  rw [gain b sub ht hc,separate E S c,inner b sub rev ha hc hs,he.1,he.exterior b hc hd,
    sorted_inv E S d ord,eq,add_assoc]

end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### Encoding an entire fibre -/

variable {E : Graph V} {c d : V → Fin n} {S A : Finset V} {t : V} {I : Finset (Fin n)}
variable {rev : Bool}

omit [Fintype V] in
theorem assign (sub : A ⊆ S) (di : Set.InjOn d S) (D : Split (S.image d) A.card) :
    ∃ c, same S c d ∧ ordered S A c ∧ A.image c = D.val ∧ Set.InjOn c S := by
  obtain ⟨f,hf,cf,of'⟩ := fill A D.val D.property.2.symm d
  have sizes : (S \ A).card = (S.image d \ D.val).card := by
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset D.property.1,
      D.property.2,card_image_iff.mpr di]
  obtain ⟨c,hc,cc,oc⟩ := fill (S \ A) _ sizes f
  have eq (x) (hx : x ∈ A) : c x = f x := oc x (by simp [hx])
  have ha : A.image c = D.val := (image_congr eq).trans cf
  have cs : S.image c = S.image d := by
    calc
      _ = ((S \ A) ∪ A).image c := by rw [sdiff_union_of_subset sub]
      _ = S.image d := by rw [image_union,cc,ha,sdiff_union_of_subset D.property.1]
  refine ⟨c,⟨cs,fun x hx => (oc x (by simp [hx])).trans
    (of' x (fun h => hx (sub h)))⟩,⟨?_,hc⟩,ha,?_⟩
  · intro i hi j hj h
    rw [eq i hi,eq j hj]
    exact hf hi hj h
  rw [← card_image_iff,cs,card_image_iff.mpr di]

omit [Fintype V] in
theorem same.sorted_unique {f : V → Fin n} (sub : A ⊆ S)
    (hc : ordered S A c) (hf : ordered S A f) (ic : Set.InjOn c S) (iF : Set.InjOn f S)
    (hs : same S c f) (h : A.image c = A.image f) : c = f := by
  have ea := mono_unique A c f hc.1 hf.1 h
  have split (u : V → Fin n) (hu : Set.InjOn u S) :
      (S \ A).image u = S.image u \ A.image u := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_image_of_mem u hx,fun h => ?_⟩
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact hn ((hu (sub hy) hx he) ▸ hy)
    intro hz
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun h => h2 (mem_image_of_mem u h)⟩,rfl⟩
  have eq : (S \ A).image c = (S \ A).image f := by rw [split c ic,split f iF,hs.1,h]
  funext x
  by_cases hx : x ∈ A
  · exact ea x hx
  by_cases h' : x ∈ S
  · exact mono_unique _ _ _ hc.2 hf.2 eq x (mem_sdiff.mpr ⟨h',hx⟩)
  exact hs.2 x h'

abbrev Ticket (S A : Finset V) := Slot (S.card-1) A.card

def endGraph (S : Finset V) (E : Graph V) (t : V) (yes : Bool) : Graph V :=
  if yes then ext E t S else E

theorem encode (b : Block S E) (sub : A ⊆ S) (hs : S.Nonempty)
    (ht : apex S E t rev) (ha : side rev S A) (I : Finset (Fin n))
    (hd : proper E d) (ord : StrictMonoOn d S) :
    ∃ g : Ticket S A → (V → Fin n),
    (∀ j, let F := endGraph S E t j.val.1
          same S (g j) d ∧ ordered S A (g j) ∧ proper E (g j) ∧
          inv (ext E t A) (g j) = inv F d + delay rev j ∧
          (proper (ext E t A) (g j) ↔ proper F d) ∧
          (proper (ext E t A) (g j) → good I (ext E t A) (g j) → good I F d)) ∧
    Function.Injective g ∧
    ∀ c, same S c d → ordered S A c → proper E c → ∃ j, g j = c := by
  obtain ⟨p,⟨hp,step⟩,rule⟩ := pivot b sub hs hd t rev I
  have hr : ((S.image d).erase p).card = S.card - 1 := by
    rw [card_erase_of_mem hp,card_image_iff.mpr (hd.inj b)]
  obtain ⟨e,he⟩ := distribute_energy _ p hp _ A.card hr rev (boost rev S t d) step
  choose g h using fun j => assign sub (hd.inj b) (e j)
  refine ⟨g,fun j => ?_,?_,?_⟩
  · obtain ⟨eq,ho,im,ic⟩ := h j
    have cp := (eq.symm.transport b hd ic).1
    obtain ⟨pr,gr⟩ := rule (g j) eq cp
    have eqp : p ∈ A.image (g j) ↔ j.val.1 = true := by rw [im,(he j).1]
    have w := combined b sub ht cp hd eq ord ha ho
    rw [im,(he j).2] at w
    refine ⟨eq,ho,cp,?_,?_,?_⟩
    · unfold endGraph
      split
      next h1 => rw [gain b Subset.rfl ht hd,w,if_pos h1];omega
      next h1 => rw [w,if_neg h1,add_zero]
    · unfold endGraph
      rw [pr,eqp]
      split
      next h1 => simp [h1]
      next h1 => simp [h1,hd]
    intro h1 h2
    have hg := gr h1 h2
    simp only [eqp] at hg
    unfold endGraph
    split <;> split at hg <;> first | exact hg | contradiction
  · intro j k eq
    exact e.injective (Subtype.ext (by rw [← (h j).2.2.1,← (h k).2.2.1,eq]))
  intro c eq ho cp
  let D : Split (S.image d) A.card :=
    ⟨A.image c,by rw [← eq.1];exact image_subset_image sub,card_image_iff.mpr ho.1.injOn⟩
  obtain ⟨j,hj⟩ := e.surjective D
  obtain ⟨same',ord',im,ic⟩ := h j
  refine ⟨j,same.sorted_unique sub ord' ho ic (cp.inj b) (same'.trans eq.symm) ?_⟩
  rw [im,hj]

end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### Disjoint union of the resulting copies -/

variable {E : Graph V} {c d : V → Fin n} {S A : Finset V} {t : V} {I : Finset (Fin n)}
variable {rev : Bool}

-- Sum a family of injections whose images partition the unmarked objects.
theorem compare {X J : Type} [Fintype J] (s : Finset X) (r : J → Finset X)
    (P : X → Prop) (Q : J → X → Prop) [DecidablePred P] [∀ j, DecidablePred (Q j)]
    (g : J → X → X)
    (onS : ∀ j, ∀ x ∈ r j, g j x ∈ s ∧ (P (g j x) → Q j x))
    (inj : ∀ j, ∀ x ∈ r j, ∀ k, ∀ y ∈ r k, g j x = g k y → j = k ∧ x = y)
    (onto : ∀ x ∈ s, ∃ j y, y ∈ r j ∧ g j y = x) :
    s.card = ∑ j, (r j).card ∧ (s.filter P).card ≤ ∑ j, ((r j).filter (Q j)).card := by
  let T := univ.sigma r
  let f := fun z : Σ _ : J, X => g z.1 z.2
  have one : Set.InjOn f T := by
    rintro ⟨j,x⟩ hx ⟨k,y⟩ hy e
    obtain ⟨rfl,rfl⟩ := inj j x (mem_sigma.mp hx).2 k y (mem_sigma.mp hy).2 e
    rfl
  have all : Set.SurjOn f T s := by
    intro x hx
    obtain ⟨j,y,hy,eq⟩ := onto x hx
    exact ⟨⟨j,y⟩,mem_sigma.mpr ⟨mem_univ _,hy⟩,eq⟩
  have inS : Set.MapsTo f T s := fun z hz => (onS _ _ (mem_sigma.mp hz).2).1
  constructor
  · rw [← card_sigma]
    exact (card_bij (fun i _ => f i) (fun _ h => inS h)
      (fun _ h _ h' e => one h h' e) (fun _ h => by obtain ⟨z,hz,hf⟩ := all h; exact ⟨z,hz,hf⟩)).symm
  have eq : (T.filter fun z => P (f z)).card = (s.filter P).card := by
    apply card_bij (fun i _ => f i)
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨inS a,b⟩
    · exact fun _ h _ h' e => one (mem_filter.mp h).1 (mem_filter.mp h').1 e
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨z,hz,rfl⟩ := all a
    exact ⟨z,mem_filter.mpr ⟨hz,b⟩,rfl⟩
  rw [← eq,← card_sigma]
  refine card_le_card fun z hz => ?_
  obtain ⟨u,v⟩ := mem_filter.mp hz
  obtain ⟨a,b⟩ := mem_sigma.mp u
  exact mem_sigma.mpr ⟨a,mem_filter.mpr ⟨b,(onS _ _ b).2 v⟩⟩

instance slotFinite (r s : ℕ) : Fintype (Slot r s) :=
  Fintype.subtype ((univ ×ˢ (range r).powerset).filter fun j =>
    j.2.card + (if j.1 then 1 else 0) = s) (by intro j; simp)

abbrev Live (S A : Finset V) (rev : Bool) (k : ℕ) :=
  {j : Ticket S A // delay rev j ≤ k}

def countSet (H : (V → Fin n) → Prop) (E : Graph V) (k : ℕ) :=
  univ.filter fun c => H c ∧ proper E c ∧ inv E c = k

def unmarked (H : (V → Fin n) → Prop) (S A : Finset V) (E : Graph V) (t : V) (k : ℕ) :=
  countSet (fun c => H c ∧ ordered S A c) (ext E t A) k

def merged (H : (V → Fin n) → Prop) (S : Finset V) (E : Graph V) (t : V)
    (k : ℕ) (yes : Bool) :=
  countSet (fun c => H c ∧ StrictMonoOn c S) (endGraph S E t yes) k

theorem memCount (H : (V → Fin n) → Prop) (E : Graph V) (k : ℕ) (c) :
    c ∈ countSet H E k ↔ H c ∧ proper E c ∧ inv E c = k := by
  simp [countSet]

omit [LinearOrder V] [Fintype V] in
theorem weaker {yes : Bool} (hd : proper (endGraph S E t yes) d) : proper E d := by
  unfold endGraph at hd
  split at hd
  · exact hd.base
  exact hd

theorem sum_law [Nonempty (V → Fin n)]
    (b : Block S E) (sub : A ⊆ S) (hs : S.Nonempty)
    (ht : apex S E t rev) (ha : side rev S A) (I : Finset (Fin n)) (k : ℕ)
    (H : (V → Fin n) → Prop) (rel : ∀ c d, same S c d → proper E c → proper E d → H c → H d) :
    let T := unmarked H S A E t k
    let J := Live S A rev k
    let F := fun j : J => endGraph S E t j.val.val.1
    let R := fun j : J => merged H S E t (k - delay rev j.val) j.val.val.1
    T.card = ∑ j, (R j).card ∧
    (T.filter (good I (ext E t A))).card ≤ ∑ j, ((R j).filter (good I (F j))).card := by
  intro T J F R
  choose! g hg using fun (d : V → Fin n) hd ho => encode b sub hs ht ha I (d := d) hd ho
  have right (j : J) (d) (hd : d ∈ R j) :
      (H d ∧ StrictMonoOn d S) ∧ proper (F j) d ∧ inv (F j) d = k - delay rev j.val :=
    (memCount _ _ _ _).mp hd
  refine compare T R (good I (ext E t A)) (fun j => good I (F j))
    (fun j d => g d j.val) ?_ ?_ ?_
  · intro j d hd
    obtain ⟨⟨dh,dord⟩,pr,w⟩ := right j d hd
    have pe := weaker pr
    obtain ⟨eq,ord,pc,inv',prop,good'⟩ := (hg d pe dord).1 j.val
    have proper' := prop.mpr pr
    refine ⟨(memCount _ _ _ _).mpr ⟨⟨rel d _ eq.symm pe pc dh,ord⟩,proper',?_⟩,good' proper'⟩
    exact inv'.trans (by rw [show inv (endGraph S E t j.val.val.1) d = _ from w,
      Nat.sub_add_cancel j.property])
  · intro j d hd j' d' hd' h
    obtain ⟨⟨_,ord⟩,pr,_⟩ := right j d hd
    obtain ⟨⟨_,ord'⟩,pr',_⟩ := right j' d' hd'
    have h1 := ((hg d (weaker pr) ord).1 j.val).1
    have h2 := ((hg d' (weaker pr') ord').1 j'.val).1
    rw [h] at h1
    have eq := (h1.symm.trans h2).unique ord ord'
    subst d'
    exact ⟨Subtype.ext ((hg d (weaker pr) ord).2.1 h),rfl⟩
  intro c hc
  obtain ⟨⟨ch,co⟩,cp,cw⟩ := (memCount (fun c => H c ∧ ordered S A c) _ _ c).mp hc
  obtain ⟨d,ord,eq,off⟩ := fill S (S.image c) (card_image_iff.mpr (cp.base.inj b)).symm c
  have same' : same S c d := ⟨eq.symm,fun x h => (off x h).symm⟩
  have dp := (same'.transport b cp.base ord.injOn).1
  obtain ⟨j,hj⟩ := (hg d dp ord).2.2 c same' co cp.base
  obtain ⟨_,_,_,w,pr,_⟩ := (hg d dp ord).1 j
  rw [hj] at w pr
  rw [cw] at w
  have hl : delay rev j ≤ k := by omega
  refine ⟨⟨j,hl⟩,d,(memCount _ _ _ _).mpr ⟨⟨rel c d same' cp.base dp ch,ord⟩,pr.mp cp,?_⟩,hj⟩
  exact (Nat.eq_sub_of_add_eq w.symm)

end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### Geometry of the two consecutive sites -/

def touch (a : Fin n → ℝ) (i j : Fin n) : Prop :=
  ¬ a i + 1 < a j ∧ ¬ a j + 1 < a i

def graph (a : Fin n → ℝ) (g : V → Fin n) : Graph V := fun i j => touch a (g i) (g j)

def put (g : V → Fin n) (S : Finset V) (b : Fin n) := fun i => if i ∈ S then b else g i

variable {a : Fin n → ℝ} {g : V → Fin n} {S A : Finset V} {t : V} {rev : Bool}
variable {u v : Fin n}

theorem touch_self (a : Fin n → ℝ) (i) : touch a i i := by
  unfold touch
  constructor <;> linarith

theorem touch_symm {i j : Fin n} : touch a i j ↔ touch a j i := and_comm

structure Zone (g : V → Fin n) (S A : Finset V) (u v : Fin n) : Prop where
  diff : u ≠ v
  mem : ∀ i, i ∈ S ↔ g i = u ∨ g i = v
  wing : ∀ i, i ∈ A ↔ g i = v
  seg : ∀ i ∈ S, ∀ j ∈ S, ∀ w ∉ S, i < w ↔ j < w

omit [Fintype V] in
theorem Zone.sub (Z : Zone g S A u v) : A ⊆ S :=
  fun i hi => (Z.mem i).mpr (.inr ((Z.wing _).mp hi))

omit [Fintype V] in
theorem Zone.other (Z : Zone g S A u v) (i) : i ∈ S \ A ↔ g i = u := by
  rw [mem_sdiff,Z.mem,Z.wing]
  exact ⟨fun h => h.1.resolve_right h.2,fun e => ⟨.inl e,fun f => Z.diff (e.symm.trans f)⟩⟩

omit [Fintype V] in
theorem Zone.out (Z : Zone g S A u v) {w} (hw : w = u ∨ w = v) (i) :
    put g S w i = w ↔ i ∈ S := by
  by_cases hi : i ∈ S
  · simp [put,hi]
  simp only [put,if_neg hi]
  exact ⟨fun h => (Z.mem i).mpr (h.symm ▸ hw),fun h => (hi h).elim⟩

omit [Fintype V] in
theorem Zone.block (Z : Zone g S A u v) (a : Fin n → ℝ) : Block S (graph a (put g S u)) where
  sym _ _ h := touch_symm.mp h
  full x hx y hy := by simp [graph,put,hx,hy,touch_self]
  twin x hx y hy z := by simp [graph,put,hx,hy]
  interval := Z.seg

-- One or zero distinguishing vertices. In the zero case take t inside S.
structure Geometry (a : Fin n → ℝ) (g : V → Fin n) (S A : Finset V)
    (u v : Fin n) (t : V) (rev : Bool) : Prop extends Zone g S A u v where
  oriented : side rev S A
  clique : touch a u v
  special : t ∉ S → ¬ touch a u (g t) ∧ touch a v (g t) ∧
    ∀ i ∈ S, if rev then t < i else i < t
  rest : ∀ i ∉ S, i ≠ t → (touch a u (g i) ↔ touch a v (g i))

theorem geometry (ha : Monotone a) (hg : Monotone g)
    (x y : V) (xy : g x < g y) (gap : ∀ i, g i ≤ g x ∨ g y ≤ g i)
    (small : (univ.filter fun i => graph a g x i ≠ graph a g y i).card ≤ 1) :
    ∃ (S A : Finset V) (u v : Fin n) (t : V) (rev : Bool),
      Geometry a g S A u v t rev ∧ S.Nonempty ∧
      (u = g x ∨ u = g y) ∧ (v = g x ∨ v = g y) := by
  have one (i j) (hi : graph a g x i ≠ graph a g y i)
      (hj : graph a g x j ≠ graph a g y j) : i = j :=
    card_le_one.mp small i (mem_filter.mpr ⟨mem_univ _,hi⟩) j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have link : touch a (g x) (g y) := by
    by_contra hn
    have d1 : graph a g x x ≠ graph a g y x := fun e =>
      hn (touch_symm.mp (e.mp (touch_self a _)))
    have d2 : graph a g x y ≠ graph a g y y := fun e => hn (e.mpr (touch_self a _))
    exact xy.ne (congrArg g (one x y d1 d2))
  let B := univ.filter fun i => g i = g x ∨ g i = g y
  have mem (i) : i ∈ B ↔ g i = g x ∨ g i = g y := by simp [B]
  have low (i) (hi : i ∈ B) : g x ≤ g i ∧ g i ≤ g y := by
    rcases (mem i).mp hi with h|h <;> rw [h] <;> exact ⟨by order,by order⟩
  have off (i) (hi : i ∉ B) : g i < g x ∨ g y < g i := by
    rw [mem,not_or] at hi
    exact (gap i).imp (fun h => h.lt_of_ne hi.1) (fun h => h.lt_of_ne (Ne.symm hi.2))
  have seg (i) (hi : i ∈ B) (j) (hj : j ∈ B) (w) (hw : w ∉ B) : i < w ↔ j < w := by
    rcases off w hw with h|h
    · exact iff_of_false (fun lt => (h.trans_le (low i hi).1).not_ge (hg lt.le))
        (fun lt => (h.trans_le (low j hj).1).not_ge (hg lt.le))
    exact iff_of_true (lt_of_not_ge (fun e => ((low i hi).2.trans_lt h).not_ge (hg e)))
      (lt_of_not_ge (fun e => ((low j hj).2.trans_lt h).not_ge (hg e)))
  let R := univ.filter fun i => g i = g y
  let L := univ.filter fun i => g i = g x
  have right : Zone g B R (g x) (g y) := ⟨xy.ne,mem,by simp [R],seg⟩
  have left : Zone g B L (g y) (g x) :=
    ⟨xy.ne',fun i => (mem i).trans or_comm,by simp [L],seg⟩
  have dirR : side false B R := by
    intro i hi j hj
    have lt : g j < g i := by rw [(right.wing i).mp hi,(right.other j).mp hj]; exact xy
    exact lt_of_not_ge fun le => lt.not_ge (hg le)
  have dirL : side true B L := by
    intro i hi j hj
    have lt : g i < g j := by rw [(left.wing i).mp hi,(left.other j).mp hj]; exact xy
    exact lt_of_not_ge fun le => lt.not_ge (hg le)
  have bx : x ∈ B := (mem x).mpr (.inl rfl)
  by_cases h : ∀ i, graph a g x i = graph a g y i
  · exact ⟨B,R,_,_,x,false,⟨right,dirR,link,fun e => (e bx).elim,
      fun i _ _ => (h i).to_iff⟩,⟨x,bx⟩,.inl rfl,.inr rfl⟩
  push Not at h
  obtain ⟨t,ht⟩ := h
  have tn : t ∉ B := by
    intro hb
    apply ht
    unfold graph
    rcases (mem t).mp hb with e|e
    · rw [e];exact propext (iff_of_true (touch_self _ _) (touch_symm.mp link))
    rw [e];exact propext (iff_of_true link (touch_self _ _))
  have rest (i) (ne : i ≠ t) : graph a g x i ↔ graph a g y i :=
    (of_not_not fun h => ne (one i t h ht)).to_iff
  have ax := ha xy.le
  unfold graph touch at ht
  rcases off t tn with lo|hi
  · have atx := ha lo.le
    have rel : touch a (g x) (g t) ∧ ¬ touch a (g y) (g t) := by
      unfold touch
      by_cases n : a (g t) + 1 < a (g x)
      · exact (ht (propext (iff_of_false (fun h => h.2 n)
          (fun h => h.2 (n.trans_le ax))))).elim
      have p : ¬ a (g x) + 1 < a (g t) := by linarith
      exact ⟨⟨p,n⟩,fun h => ht (propext (iff_of_true ⟨p,n⟩ h))⟩
    refine ⟨B,L,_,_,t,true,⟨left,dirL,touch_symm.mp link,fun _ => ⟨rel.2,rel.1,?_⟩,
      fun i _ ne => (rest i ne).symm⟩,⟨x,bx⟩,.inr rfl,.inl rfl⟩
    intro i hi
    exact lt_of_not_ge fun le => (lo.trans_le (low i hi).1).not_ge (hg le)
  have aty := ha hi.le
  have rel : ¬ touch a (g x) (g t) ∧ touch a (g y) (g t) := by
    unfold touch
    by_cases n : a (g y) + 1 < a (g t)
    · exact (ht (propext (iff_of_false (fun h => h.1 (lt_of_le_of_lt (by linarith) n))
        (fun h => h.1 n)))).elim
    have p : ¬ a (g t) + 1 < a (g y) := by linarith
    exact ⟨fun h => ht (propext (iff_of_true h ⟨n,p⟩)),⟨n,p⟩⟩
  refine ⟨B,R,_,_,t,false,⟨right,dirR,link,fun _ => ⟨rel.1,rel.2,?_⟩,
    fun i _ ne => rest i ne⟩,⟨x,bx⟩,.inl rfl,.inr rfl⟩
  intro i hi'
  exact lt_of_not_ge fun le => ((low i hi').2.trans_lt hi).not_ge (hg le)

end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### Identifying the two contractions -/

variable {a : Fin n → ℝ} {g : V → Fin n} {S A : Finset V} {t : V} {rev : Bool}
variable {u v : Fin n} {c d : V → Fin n}

omit [Fintype V] in
theorem Geometry.head (Z : Geometry a g S A u v t rev) : apex S (graph a (put g S u)) t rev := by
  intro h i hi
  refine ⟨?_,(Z.special h).2.2 i hi⟩
  simp only [graph,put,if_neg h,if_pos hi]
  exact fun e => (Z.special h).1 (touch_symm.mp e)

omit [Fintype V] in
theorem Geometry.realize (Z : Geometry a g S A u v t rev) (B : Finset V) (sub : B ⊆ S)
    (w : V → Fin n) (inside : ∀ i ∈ S, w i = if i ∈ B then v else u)
    (off : ∀ i ∉ S, w i = g i) :
    graph a w = ext (graph a (put g S u)) t B := by
  have one (i) (hi : i ∈ S) (j) (hj : j ∉ S) :
      graph a w i j ↔ ext (graph a (put g S u)) t B i j := by
    have jn : j ∉ B := fun h => hj (sub h)
    simp only [graph,ext,put,inside i hi,off j hj,if_pos hi,if_neg hj,jn,
      and_false,false_or]
    by_cases h : i ∈ B
    · simp only [h,true_and]
      by_cases jt : j = t
      · subst j
        exact iff_of_true (Z.special hj).2.1 (.inr rfl)
      simp [jt,Z.rest j hj jt]
    simp [h]
  funext i j
  apply propext
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · have h : graph a w i j := by
        unfold graph
        rw [inside i hi,inside j hj]
        split_ifs <;> first | exact touch_self _ _ | exact Z.clique | exact touch_symm.mp Z.clique
      exact iff_of_true h (.inl ((Z.toZone.block a).full i hi j hj))
    exact one i hi j hj
  by_cases hj : j ∈ S
  · have sym (x y) : ext (graph a (put g S u)) t B x y →
        ext (graph a (put g S u)) t B y x := by
      rintro (h|⟨h,h'⟩|⟨h,h'⟩)
      · exact .inl (touch_symm.mp h)
      · exact .inr (.inr ⟨h',h⟩)
      exact .inr (.inl ⟨h',h⟩)
    exact touch_symm.trans ((one j hj i hi).trans ⟨sym _ _,sym _ _⟩)
  have ni : i ∉ B := fun h => hi (sub h)
  have nj : j ∉ B := fun h => hj (sub h)
  simp [ext,graph,put,off i hi,off j hj,hi,hj,ni,nj]

omit [Fintype V] in
theorem Geometry.source (Z : Geometry a g S A u v t rev) :
    graph a g = ext (graph a (put g S u)) t A := by
  refine Z.realize A Z.sub g (fun i hi => ?_) (fun _ _ => rfl)
  split
  next h => exact (Z.wing _).mp h
  next h => exact (Z.other _).mp (mem_sdiff.mpr ⟨hi,h⟩)

omit [Fintype V] in
theorem Geometry.target (Z : Geometry a g S A u v t rev) (k : Bool) :
    graph a (put g S (if k then v else u)) = endGraph S (graph a (put g S u)) t k := by
  cases k
  · rfl
  exact Z.realize S Subset.rfl (put g S v) (fun i hi => by simp [put,hi]) (fun i hi => by simp [put,hi])

def sortedAt (g : V → Fin n) (c : V → Fin n) : Prop :=
  ∀ x y, x < y → g x = g y → c x < c y

def beyond (S : Finset V) (g : V → Fin n) (c : V → Fin n) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, x < y → g x = g y → c x < c y

omit [Fintype V] in
theorem Zone.pre (Z : Zone g S A u v) (c : V → Fin n) :
    sortedAt g c ↔ beyond S g c ∧ ordered S A c := by
  constructor
  · intro h
    exact ⟨fun i _ j _ => h i j,fun i hi j hj l =>
      h i j l (((Z.wing i).mp hi).trans ((Z.wing j).mp hj).symm),fun i hi j hj l =>
      h i j l (((Z.other i).mp hi).trans ((Z.other j).mp hj).symm)⟩
  rintro ⟨f,hn,hf⟩ i j lt e
  have st : i ∈ S ↔ j ∈ S := by rw [Z.mem,Z.mem,e]
  by_cases h : i ∈ S
  · rcases (Z.mem i).mp h with d|d
    · exact hf ((Z.other i).mpr d) ((Z.other j).mpr (e.symm.trans d)) lt
    exact hn ((Z.wing i).mpr d) ((Z.wing j).mpr (e.symm.trans d)) lt
  exact f i h j (fun hj => h (st.mpr hj)) lt e

omit [Fintype V] in
theorem Zone.post (Z : Zone g S A u v) (c : V → Fin n) (w) (hw : w = u ∨ w = v) :
    sortedAt (put g S w) c ↔ beyond S g c ∧ StrictMonoOn c S := by
  constructor
  · intro h
    exact ⟨fun i hi j hj l e => h i j l (by simp [put,hi,hj,e]),
      fun i hi j hj l => h i j l (((Z.out hw _).mpr hi).trans ((Z.out hw _).mpr hj).symm)⟩
  rintro ⟨f,h⟩ i j lt e
  have st : i ∈ S ↔ j ∈ S := by rw [← Z.out hw,← Z.out hw,e]
  by_cases hi : i ∈ S
  · exact h hi (st.mp hi) lt
  have hj : j ∉ S := fun h => hi (st.mpr h)
  exact f i hi j hj lt (by simpa only [put,if_neg hi,if_neg hj] using e)

end

section
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-! ### Counting with the palette and content fixed -/

variable {a : Fin n → ℝ} {g : V → Fin n} {S A : Finset V} {t : V} {rev : Bool}
variable {u v : Fin n} {c d : V → Fin n}

def states (I : Finset (Fin n)) (a : Fin n → ℝ) (g : V → Fin n) (k : ℕ) :=
  univ.filter fun c : V → Fin n =>
    (∀ x, c x ∈ I) ∧ proper (graph a g) c ∧ sortedAt g c ∧ inv (graph a g) c = k

def test (I : Finset (Fin n)) (g : V → Fin n) (S : Finset V)
    (D : Fin n →₀ ℕ) (c : V → Fin n) : Prop :=
  (∀ x, c x ∈ I) ∧ beyond S g c ∧ mass c = D

theorem test_same {I D} {E : Graph V} (b : Block S E)
    (h : same S c d) (hc : proper E c) (hd : proper E d)
    (ok : test I g S D c) : test I g S D d := by
  obtain ⟨σ,_,_,eq⟩ := have_perm S c d (hc.inj b) (hd.inj b) h.1 h.2
  refine ⟨fun x => ?_,fun x hx y hy lt e => ?_,
    (h.transport b hc (hd.inj b)).2.1.symm.trans ok.2.2⟩
  · obtain ⟨i,rfl⟩ := σ.surjective x
    rw [eq]
    exact ok.1 i
  rw [← h.2 x hx,← h.2 y hy]
  exact ok.2.1 x hx y hy lt e

theorem at_source (Z : Geometry a g S A u v t rev) (I : Finset (Fin n)) (k : ℕ)
    (D : Fin n →₀ ℕ) :
    ((states I a g k).filter fun c => mass c = D) =
      unmarked (test I g S D) S A (graph a (put g S u)) t k := by
  ext c
  simp only [states,mem_filter,mem_univ,true_and,unmarked,memCount,test,Z.source,
    Z.toZone.pre]
  tauto

theorem at_target (Z : Geometry a g S A u v t rev) (I : Finset (Fin n)) (k : ℕ)
    (D : Fin n →₀ ℕ) (yes : Bool) :
    ((states I a (put g S (if yes then v else u)) k).filter fun c => mass c = D) =
      merged (test I g S D) S (graph a (put g S u)) t k yes := by
  have hw : (if yes then v else u) = u ∨ (if yes then v else u) = v := by split <;> simp
  ext c
  simp only [states,mem_filter,mem_univ,true_and,merged,memCount,test,Z.target,
    Z.toZone.post c _ hw]
  tauto

theorem all_sites (Z : Geometry a g S A u v t rev) (hs : S.Nonempty)
    (I : Finset (Fin n)) (k : ℕ) (D : Fin n →₀ ℕ) :
    let J := Live S A rev k
    let h := fun j : J => put g S (if j.val.val.1 then v else u)
    let w := fun j : J => k - delay rev j.val
    ((states I a g k).filter fun c => mass c = D).card =
      ∑ j : J, ((states I a (h j) (w j)).filter fun c => mass c = D).card ∧
    ((states I a g k).filter fun c => mass c = D ∧ good I (graph a g) c).card ≤
      ∑ j : J, ((states I a (h j) (w j)).filter fun c =>
        mass c = D ∧ good I (graph a (h j)) c).card := by
  have b := Z.toZone.block a
  let _ : Nonempty (V → Fin n) := ⟨g⟩
  have e := sum_law b Z.sub hs Z.head Z.oriented I k (test I g S D)
    (fun _ _ h hc hd ok => test_same b h hc hd ok)
  intro J h w
  unfold h w
  simp only [← filter_filter,at_source Z,at_target Z,Z.source,Z.target]
  exact e

theorem law (I : Finset (Fin n)) (ha : Monotone a) (hg : Monotone g)
    (x y : V) (xy : g x < g y) (gap : ∀ i, g i ≤ g x ∨ g y ≤ g i)
    (small : (univ.filter fun i => graph a g x i ≠ graph a g y i).card ≤ 1) (k : ℕ) :
    ∃ (m : ℕ) (b : Fin m → Fin n) (w : Fin m → ℕ),
      (∀ j, b j = g x ∨ b j = g y) ∧
      let h := fun j i => if g i = g x ∨ g i = g y then b j else g i
      ∀ D : Fin n →₀ ℕ,
      ((states I a g k).filter fun c => mass c = D).card =
        ∑ j, ((states I a (h j) (w j)).filter fun c => mass c = D).card ∧
      ((states I a g k).filter fun c => mass c = D ∧ good I (graph a g) c).card ≤
        ∑ j, ((states I a (h j) (w j)).filter fun c =>
          mass c = D ∧ good I (graph a (h j)) c).card := by
  obtain ⟨S,A,u,v,t,r,Z,hs,hu,hv⟩ := geometry ha hg x y xy gap small
  let J := Live S A r k
  let f := Fintype.equivFin J
  let b := fun j : J => if j.val.val.1 then v else u
  let w := fun j : J => k - delay r j.val
  have cover (i) : i ∈ S ↔ g i = g x ∨ g i = g y := by
    rw [Z.mem]
    rcases hu with eu|eu <;> rcases hv with ev|ev
    · exact (Z.diff (eu.trans ev.symm)).elim
    · rw [eu,ev]
    · rw [eu,ev,or_comm]
    exact (Z.diff (eu.trans ev.symm)).elim
  have site (z : Fin n) : put g S z = fun i => if g i = g x ∨ g i = g y then z else g i := by
    funext i; simp only [put,cover]
  refine ⟨Fintype.card J,fun j => b (f.symm j),fun j => w (f.symm j),
    fun j => ?_,?_⟩
  · simp only [b]
    split <;> assumption
  intro h D
  unfold h
  have he := all_sites Z hs I k D
  constructor
  · refine he.1.trans (Fintype.sum_equiv f _ _ fun j => ?_)
    simp only [site,f.symm_apply_apply,b,w]
  refine he.2.trans_eq (Fintype.sum_equiv f _ _ fun j => ?_)
  simp only [site,f.symm_apply_apply,b,w]

end

end SiteShift
end

open SiteShift

theorem OMA.solution : OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1.H1 := by
  intro n I _ V _ e a ha G N A L S M P C g hg x y h k
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  have mono : Monotone g := by
    intro i j ij
    rcases ij.eq_or_lt with rfl|lt
    · exact le_rfl
    exact hg i j lt
  have eq : (univ.filter fun i => graph a g x i ≠ graph a g y i) =
      (univ.filter fun i => N g x i ≠ N g y i) := by
    ext i
    simp only [mem_filter]
    rfl
  have hsmall : (univ.filter fun i => graph a g x i ≠ graph a g y i).card ≤ 1 := by
    rw [eq]
    exact h.2.2
  obtain ⟨m,b,w,hw,hh⟩ := law I ha mono x y h.1 h.2.1 hsmall k
  have order (i j : V) : i < j ↔ e i < e j := Iff.rfl
  have sets (u : G) (l) : S u l = states I a u l := by
    ext c
    simp only [S,states,mem_filter,proper,sortedAt,inv,order,graph,touch,N]
    congr!
  refine ⟨m,b,w,hw,?_⟩
  intro u d
  have first (v : G) (l : ℕ) : ((S v l).filter fun c => C c = d) =
      ((states I a v l).filter fun c => mass c = d) := by
    ext c
    simp only [mem_filter,sets]
    rfl
  have second (v : G) (l : ℕ)
      [dd : DecidablePred (fun c => C c = d ∧ M v c)] :
      (@Finset.filter _ (fun c => C c = d ∧ M v c) dd (S v l)) =
      ((states I a v l).filter fun c => mass c = d ∧ good I (graph a v) c) := by
    ext c
    simp only [mem_filter,sets]
    rfl
  simp only [first,second]
  exact hh d

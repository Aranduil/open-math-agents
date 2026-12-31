import OMAStatements.S_mo_271154

open Set Filter Order FirstOrder OMA.S_mo_271154
open scoped Classical
noncomputable section
namespace Gen271154

variable {P : Type} [Preorder P]

inductive N (P : Type) : Type 1
  | mk (I : Type) (d : I → Set P) (v : I → N P)

inductive Key (P : Type) : Type 1
  | obj (I : Type) (i : I)
  | nm (x : N P)

def key {I : Type} (i : I) : Key P := .obj I i

omit [Preorder P] in
lemma key_inj {I : Type} : Function.Injective (key (P := P) (I := I)) := by
  intro a b h
  unfold key at h
  injection h

structure Pt (P : Type) [Preorder P] where
  s : Set (Key P)
  ct : s.Countable
  g : Set P
  sub : ∀ p ∈ g, key p ∈ s
  dir : DirectedOn (· ≤ ·) g
  low : ∀ p ∈ g, ∀ q, key q ∈ s → q ≤ p → q ∈ g

variable {I J : Type}

def Pt.has (t : Pt P) (i : I) := key i ∈ t.s
def Pt.kn (t : Pt P) (a : N P) := Key.nm a ∈ t.s
def Pt.hit (t : Pt P) (D : Set P) := ∃ p ∈ t.g, p ∈ D

def Gen (t : Pt P) := ∀ D : Cofinal P, t.has D → t.hit D.carrier

abbrev Rule (P : Type) := List (Key P) → Set (Key P)
def Ctbl (f : Rule P) := ∀ l, (f l).Countable
def ClosedAt (f : Rule P) (S : Set (Key P)) :=
  ∀ l, (∀ x ∈ l, x ∈ S) → f l ⊆ S

def F (P : Type) [Preorder P] : Filter (Pt P) where
  sets := {A | ∃ f : Rule P, Ctbl f ∧ ∀ t, ClosedAt f t.s → Gen t → t ∈ A}
  univ_sets := ⟨fun _ => ∅, fun _ => countable_empty, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨f, h, e⟩ h'
    exact ⟨f, h, fun t ht hg => h' (e t ht hg)⟩
  inter_sets := by
    rintro _ _ ⟨f, h, e⟩ ⟨g, k, r⟩
    exact ⟨fun l => f l ∪ g l, fun l => (h l).union (k l),
      fun t ht hg => ⟨e t (fun l hl => (union_subset_iff.mp (ht l hl)).1) hg,
        r t (fun l hl => (union_subset_iff.mp (ht l hl)).2) hg⟩⟩

lemma diag {A : Key P → Pt P → Prop} (h : ∀ i, ∀ᶠ t in F P, A i t) :
    ∀ᶠ t in F P, ∀ i ∈ t.s, A i t := by
  change ∀ i, ∃ f : Rule P, Ctbl f ∧ ∀ t, ClosedAt f t.s → Gen t → A i t at h
  choose f c e using h
  refine ⟨fun l => match l with | [] => ∅ | a::l => f a l, ?_, ?_⟩
  · rintro (_ | ⟨a,l⟩)
    · exact countable_empty
    exact c a l
  · intro t ht hg i hi
    exact e i t (fun l hl => ht (i::l) (by simpa using And.intro hi hl)) hg

lemma allKey {X : Type*} (k : X → Key P)
    {B : X → Pt P → Prop} (h : ∀ i, ∀ᶠ t in F P, B i t)
    (hk : Function.Injective k) :
    ∀ᶠ t in F P, ∀ i, k i ∈ t.s → B i t := by
  have H : ∀ a, ∀ᶠ t in F P, ∀ i, k i = a → B i t := by
    intro a
    by_cases ha : ∃ i, k i = a
    · obtain ⟨i, rfl⟩ := ha
      filter_upwards [h i] with t ht j hj
      rwa [hk hj]
    exact Eventually.of_forall fun _ i hi => (ha ⟨i, hi⟩).elim
  filter_upwards [diag H] with t ht i hi
  exact ht _ hi i rfl

lemma allS {A : I → Pt P → Prop} (h : ∀ i, ∀ᶠ t in F P, A i t) :
    ∀ᶠ t in F P, ∀ i, t.has i → A i t :=
  allKey key h key_inj

lemma allN {A : N P → Pt P → Prop} (h : ∀ i, ∀ᶠ t in F P, A i t) :
    ∀ᶠ t in F P, ∀ i, t.kn i → A i t :=
  allKey Key.nm h (fun _ _ => Key.nm.inj)

lemma allC {X : Type*} [Countable X] {A : X → Pt P → Prop}
    (h : ∀ i, ∀ᶠ t in F P, A i t) : ∀ᶠ t in F P, ∀ i, A i t := by
  change ∀ i, ∃ f : Rule P, Ctbl f ∧ ∀ t, ClosedAt f t.s → Gen t → A i t at h
  choose f c e using h
  exact ⟨fun l => ⋃ i, f i l, fun l => countable_iUnion fun i => c i l,
    fun t ht hg i => e i t (fun l hl => (iUnion_subset_iff.mp (ht l hl)) i) hg⟩

lemma see (i : I) : ∀ᶠ t in F P, t.has i :=
  ⟨fun _ => {key i}, fun _ => countable_singleton _, fun _ h _ =>
    h [] (by simp) (mem_singleton _)⟩

lemma know (a : N P) : ∀ᶠ t in F P, t.kn a :=
  ⟨fun _ => {Key.nm a}, fun _ => countable_singleton _, fun _ h _ =>
    h [] (by simp) (mem_singleton _)⟩

lemma meet {D : Set P} (h : IsCofinal D) : ∀ᶠ t in F P, t.hit D := by
  let d : Cofinal P := ⟨D, h⟩
  have g : ∀ᶠ t in F P, Gen t :=
    ⟨fun _ => ∅, fun _ => countable_empty, fun _ _ hg => hg⟩
  filter_upwards [g, see d] with t ht hd
  exact ht d hd

lemma closedSet (f : Rule P) (hf : Ctbl f) (p : P) :
    ∃ S : Set (Key P), S.Countable ∧ key p ∈ S ∧ ClosedAt f S ∧
      ∀ D : Cofinal P, key D ∈ S → ∀ q : P, key q ∈ S → key (D.above q) ∈ S := by
  let add := fun S : Set (Key P) =>
    S ∪ (⋃ l : List S, f (l.map Subtype.val)) ∪
    (⋃ d : {d : Cofinal P // key d ∈ S}, ⋃ a : {a : P // key a ∈ S},
      {key (d.val.above a.val)})
  let u : ℕ → Set (Key P) := Nat.rec {key p} (fun _ S => add S)
  have hu : Monotone u := monotone_nat_of_le_succ fun n _ h => Or.inl (Or.inl h)
  have hc : ∀ n, (u n).Countable := by
    intro n
    induction n with
    | zero => exact countable_singleton _
    | succ n ih =>
      have := ih.to_subtype
      have : Countable {d : Cofinal P // key d ∈ u n} := (ih.preimage key_inj).to_subtype
      have : Countable {a : P // key a ∈ u n} := (ih.preimage key_inj).to_subtype
      exact (ih.union (countable_iUnion fun _ => hf _)).union
        (countable_iUnion fun _ => countable_iUnion fun _ => countable_singleton _)
  refine ⟨⋃ n, u n, countable_iUnion hc, mem_iUnion.mpr ⟨0, mem_singleton _⟩, ?_, ?_⟩
  · intro l hl
    have : ∃ n, ∀ x ∈ l, x ∈ u n := by
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons x l ih =>
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hl x (by simp))
        obtain ⟨j, hj⟩ := ih (fun y hy => hl y (by simp [hy]))
        refine ⟨max i j, ?_⟩
        simp only [List.forall_mem_cons]
        exact ⟨hu (le_max_left _ _) hi, fun y hy => hu (le_max_right _ _) (hj y hy)⟩
    obtain ⟨n, hn⟩ := this
    let l' : List ↥(u n) := l.attach.map fun x => ⟨x.val, hn x.val x.property⟩
    have hl' : l'.map Subtype.val = l := by simp [l', Function.comp_def]
    intro x hx
    exact mem_iUnion.mpr ⟨n+1, Or.inl (Or.inr (mem_iUnion.mpr ⟨l', by rwa [hl']⟩))⟩
  · intro D hD q hq
    obtain ⟨n, hn⟩ := mem_iUnion.mp hD
    obtain ⟨m, hm⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨max n m + 1, Or.inr (mem_iUnion.mpr
      ⟨⟨D, hu (le_max_left _ _) hn⟩, mem_iUnion.mpr
        ⟨⟨q, hu (le_max_right _ _) hm⟩, mem_singleton _⟩⟩)⟩

lemma possible (p : P) {A : Pt P → Prop} (ha : ∀ᶠ t in F P, A t) :
    ∃ t, p ∈ t.g ∧ A t := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨s, cs, hp, hs, hc⟩ := closedSet f hf p
  let Q := {q : P // key q ∈ s}
  let L := {d : Cofinal P // key d ∈ s}
  have : Countable L := (cs.preimage key_inj).to_subtype
  let := Encodable.ofCountable L
  let d : L → Cofinal Q := fun D => ⟨{q | q.val ∈ D.val}, fun q =>
    ⟨⟨_, hc D.val D.property q.val q.property⟩, D.val.above_mem q.val, D.val.le_above q.val⟩⟩
  let G := idealOfCofinals (⟨p,hp⟩ : Q) d
  let t : Pt P := {
    s := s
    ct := cs
    g := Subtype.val '' (G : Set Q)
    sub := by rintro _ ⟨q, _, rfl⟩; exact q.property
    dir := by
      rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
      obtain ⟨u, hu, a, b⟩ := G.directed q hq r hr
      exact ⟨_, ⟨u, hu, rfl⟩, a, b⟩
    low := by
      rintro _ ⟨q, hq, rfl⟩ r hr le
      exact ⟨⟨r, hr⟩, G.lower (show (⟨r,hr⟩ : Q) ≤ q from le) hq, rfl⟩ }
  refine ⟨t, ⟨⟨p, hp⟩, mem_idealOfCofinals _ d, rfl⟩, h t hs ?_⟩
  intro D hD
  obtain ⟨q, hq, hg⟩ := cofinal_meets_idealOfCofinals (⟨p,hp⟩ : Q) d ⟨D,hD⟩
  exact ⟨_, ⟨q, hg, rfl⟩, hq⟩

def Good (A : Pt P → Prop) := ∃ D : Set P, ∀ᶠ t in F P, A t ↔ t.hit D

variable {A B : Pt P → Prop}

lemma Good.congr (h : Good A) (e : ∀ᶠ t in F P, A t ↔ B t) : Good B := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D, (e.and hD).mono fun _ h => h.1.symm.trans h.2⟩

def forces (A : Pt P → Prop) (p : P) := ∀ᶠ t in F P, p ∈ t.g → A t

lemma stronger {p q : P} (h : forces A p) (e : p ≤ q) : forces A q := by
  filter_upwards [h, see p] with t ht hp hq
  exact ht (t.low q hq p hp e)

lemma Good.truth (h : Good A) : ∀ᶠ t in F P, A t ↔ t.hit (forces A) := by
  obtain ⟨D, hD⟩ := h
  filter_upwards [hD, allS (fun p : P => show ∀ᶠ t in F P, forces A p → p ∈ t.g → A t from by
    by_cases hp : forces A p
    · exact hp.mono fun _ ht _ => ht
    exact Eventually.of_forall fun _ h => (hp h).elim)] with t ht ha
  constructor
  · intro h
    obtain ⟨p,hp,hd⟩ := ht.mp h
    exact ⟨p,hp,hD.mono fun _ ht' hg => ht'.mpr ⟨p,hg,hd⟩⟩
  rintro ⟨p,hp,hf⟩
  exact ha p (t.sub p hp) hf hp

lemma Good.neg (h : Good A) : Good (fun t => ¬ A t) := by
  let E := {p : P | ∀ q, p ≤ q → ¬ forces A q}
  have hd : IsCofinal (forces A ∪ E) := by
    intro p
    by_cases he : ∃ q, forces A q ∧ p ≤ q
    · obtain ⟨q,hq,hpq⟩ := he
      exact ⟨q, Or.inl hq, hpq⟩
    exact ⟨p, Or.inr fun q a hq => he ⟨q,hq,a⟩, le_rfl⟩
  refine ⟨E, ?_⟩
  filter_upwards [h.truth, meet hd] with t ht hd'
  rw [ht]
  constructor
  · rintro h
    obtain ⟨p,hp,he|he⟩ := hd'
    · exact (h ⟨p,hp,he⟩).elim
    exact ⟨p,hp,he⟩
  rintro ⟨p,hp,he⟩ ⟨q,hq,hdq⟩
  obtain ⟨r,_,a,b⟩ := t.dir p hp q hq
  exact he r a (stronger hdq b)

lemma Good.or (h : Good A) (k : Good B) : Good (fun t => A t ∨ B t) := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨E,hE⟩ := k
  refine ⟨D ∪ E, ?_⟩
  filter_upwards [hD,hE] with t a b
  rw [a,b]
  simp only [Pt.hit, mem_union]
  grind

lemma Good.and (h : Good A) (k : Good B) : Good (fun t => A t ∧ B t) :=
  (h.neg.or k.neg).neg.congr (Eventually.of_forall fun _ => by tauto)

lemma Good.imp (h : Good A) (k : Good B) : Good (fun t => A t → B t) :=
  (h.neg.or k).congr (Eventually.of_forall fun _ => by tauto)

lemma goodConst (a : Prop) : Good (fun _ : Pt P => a) := by
  have hf : Good (fun _ : Pt P => False) :=
    ⟨∅, Eventually.of_forall fun _ => by simp [Pt.hit]⟩
  by_cases h : a
  · exact hf.neg.congr (Eventually.of_forall fun _ => by simp [h])
  exact hf.congr (Eventually.of_forall fun _ => by simp [h])

lemma goodEx {X : Type*} (k : X → Key P) (hk : Function.Injective k)
    {A : X → Pt P → Prop} (h : ∀ i, Good (A i)) :
    Good (fun t => ∃ i, k i ∈ t.s ∧ A i t) := by
  let R := fun p => ∃ i, forces (A i) p
  have hw : ∀ p, ∀ᶠ t in F P, R p → ∃ i, k i ∈ t.s ∧ forces (A i) p := by
    intro p
    by_cases hr : R p
    · obtain ⟨i,hi⟩ := hr
      exact ⟨fun _ => {k i}, fun _ => countable_singleton _, fun _ ht _ _ =>
        ⟨i,ht [] (by simp) (mem_singleton _),hi⟩⟩
    exact Eventually.of_forall fun _ hp => (hr hp).elim
  refine ⟨R, ?_⟩
  filter_upwards [allKey k (fun i => (h i).truth) hk, allS hw] with t ht hu
  constructor
  · rintro ⟨i,hi,ha⟩
    obtain ⟨p,hp,hf⟩ := (ht i hi).mp ha
    exact ⟨p,hp,i,hf⟩
  rintro ⟨p,hp,hr⟩
  obtain ⟨i,hi,hf⟩ := hu p (t.sub p hp) hr
  exact ⟨i,hi,(ht i hi).mpr ⟨p,hp,hf⟩⟩

lemma exS {A : I → Pt P → Prop} (h : ∀ i, Good (A i)) :
    Good (fun t => ∃ i, t.has i ∧ A i t) := goodEx key key_inj h

lemma exN {A : N P → Pt P → Prop} (h : ∀ i, Good (A i)) :
    Good (fun t => ∃ i, t.kn i ∧ A i t) := goodEx Key.nm (fun _ _ => Key.nm.inj) h

lemma faS {A : I → Pt P → Prop} (h : ∀ i, Good (A i)) :
    Good (fun t => ∀ i, t.has i → A i t) :=
  (exS fun i => (h i).neg).neg.congr (Eventually.of_forall fun _ => by simp)


abbrev V := ZFSet.{0}
def vs (t : Pt P) (a : I → Prop) (f : I → V) :=
  ZFSet.range fun i : {i // t.has i ∧ a i} => f i.val

lemma mvs {t : Pt P} {a : I → Prop} {f : I → V} {x : V} :
    x ∈ vs t a f ↔ ∃ i, t.has i ∧ a i ∧ f i = x := by
  simp [vs, ZFSet.mem_range, and_assoc]

def val (t : Pt P) : N P → V
  | .mk _ d v => vs t (fun i => t.hit (d i)) (fun i => val t (v i))

def Rep (x : Pt P → V) := ∃ a : N P, ∀ᶠ t in F P, val t a = x t
def In (t : Pt P) (x : V) := ∃ a, t.kn a ∧ val t a = x

lemma rv (a : N P) : Rep (fun t => val t a) :=
  ⟨a, Eventually.of_forall fun _ => rfl⟩

variable {x y : Pt P → V}
lemma Rep.ins (h : Rep x) : ∀ᶠ t in F P, In t (x t) := by
  obtain ⟨a,ha⟩ := h
  filter_upwards [know a,ha] with t ht he
  exact ⟨a,ht,he⟩

lemma Rep.congr (h : Rep x) (e : ∀ᶠ t in F P, x t = y t) : Rep y := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,(ha.and e).mono fun _ ht => ht.1.trans ht.2⟩

lemma rs {a : I → Pt P → Prop} {f : I → Pt P → V}
    (ha : ∀ i, Good (a i)) (hf : ∀ i, Rep (f i)) :
    Rep (fun t => vs t (fun i => a i t) (fun i => f i t)) := by
  choose d hd using ha
  choose v hv using hf
  refine ⟨.mk I d v, ?_⟩
  filter_upwards [allS hd,allS hv] with t ht hu
  apply ZFSet.ext
  intro z
  simp only [val, mvs]
  exact exists_congr fun i => and_congr_right fun hi => by rw [ht i hi, hu i hi]

lemma hitG (D : Set P) : Good (fun t : Pt P => t.hit D) :=
  ⟨D, Eventually.of_forall fun _ => Iff.rfl⟩

lemma veq (a b : N P) : Good (fun t => val t a = val t b) := by
  induction a generalizing b with
  | mk I d v ih =>
    cases b with
    | mk J e w =>
      have l := faS fun i => (hitG (d i)).imp
        (exS fun j => (hitG (e j)).and (ih i (w j)))
      have r := faS fun j => (hitG (e j)).imp
        (exS fun i => (hitG (d i)).and (ih i (w j)))
      apply (l.and r).congr
      refine Eventually.of_forall fun t => ?_
      simp only [val]
      constructor
      · rintro ⟨h,k⟩
        apply ZFSet.ext
        intro z
        rw [mvs, mvs]
        constructor
        · rintro ⟨i,hi,hd,rfl⟩
          obtain ⟨j,hj,he,eq⟩ := h i hi hd
          exact ⟨j,hj,he,eq.symm⟩
        rintro ⟨j,hj,he,rfl⟩
        exact k j hj he
      intro eq
      constructor
      · intro i hi hd
        have H := (mvs (t := t) (a := fun i => t.hit (d i)) (f := fun i => val t (v i))).mpr
          ⟨i,hi,hd,rfl⟩
        rw [eq,mvs] at H
        obtain ⟨j,hj,he,hh⟩ := H
        exact ⟨j,hj,he,hh.symm⟩
      intro j hj he
      apply (mvs (t := t) (a := fun i => t.hit (d i)) (f := fun i => val t (v i))).mp
      rw [eq]
      exact mvs.mpr ⟨j,hj,he,rfl⟩

lemma Rep.eq (h : Rep x) (k : Rep y) : Good (fun t => x t = y t) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  apply (veq a b).congr
  filter_upwards [ha,hb] with t ht hu
  rw [ht,hu]

lemma Rep.mem (h : Rep x) (k : Rep y) : Good (fun t => x t ∈ y t) := by
  obtain ⟨⟨I,d,v⟩,ha⟩ := k
  apply (exS fun i => (hitG (d i)).and ((rv (v i)).eq h)).congr
  filter_upwards [ha] with t ht
  rw [← ht,val,mvs]

lemma Rep.two (h : Rep x) (k : Rep y) : Rep (fun t => {x t,y t}) := by
  apply (rs (I := Bool) (a := fun _ _ => True) (f := fun b => if b then x else y)
    (fun _ => goodConst _) (by intro b; cases b <;> simp [h,k])).congr
  filter_upwards [see true,see false] with t a b
  apply ZFSet.ext
  intro z
  simp [mvs,Bool.exists_bool,a,b,eq_comm,or_comm]

lemma Rep.op (h : Rep x) (k : Rep y) : Rep (fun t => ZFSet.pair (x t) (y t)) := by
  have H := (h.two h).two (h.two k)
  simpa [ZFSet.pair] using H

lemma exV {a : Pt P → V → Prop}
    (h : ∀ n : N P, Good (fun t => a t (val t n))) :
    Good (fun t => ∃ z, In t z ∧ a t z) := by
  apply (exN h).congr
  refine Eventually.of_forall fun t => ?_
  exact ⟨fun ⟨n,hn,e⟩ => ⟨_,⟨n,hn,rfl⟩,e⟩, by rintro ⟨_,⟨n,hn,rfl⟩,e⟩; exact ⟨n,hn,e⟩⟩

lemma transV : ∀ᶠ t in F P, ∀ x, In t x → ∀ y ∈ x, In t y := by
  have h : ∀ a : N P, ∀ᶠ t in F P, ∀ y ∈ val t a, In t y := by
    rintro ⟨I,d,v⟩
    filter_upwards [allS fun i => know (v i)] with t ht y hy
    rw [val,mvs] at hy
    obtain ⟨i,hi,_,rfl⟩ := hy
    exact ⟨_,ht i hi,rfl⟩
  filter_upwards [allN h] with t ht x hx
  obtain ⟨a,ha,rfl⟩ := hx
  exact ht a ha


lemma pairS : ∀ᶠ t in F P, ∀ i : I, ∀ j : J, t.has (i,j) ↔ t.has i ∧ t.has j := by
  filter_upwards [allS fun i : I => allS fun j : J => see (P := P) (i,j),
    allS fun a : I × J => (see (P := P) a.1).and (see a.2)] with t h k i j
  exact ⟨k (i,j), fun a => h i a.1 j a.2⟩

lemma allV {a : Pt P → V → Prop} (h : ∀ n : N P, ∀ᶠ t in F P, a t (val t n)) :
    ∀ᶠ t in F P, ∀ z, In t z → a t z := by
  filter_upwards [allN h] with t ht z hz
  obtain ⟨n,hn,rfl⟩ := hz
  exact ht n hn

lemma Rep.cover (h : Rep x) : ∃ (I : Type) (f : I → Pt P → V), (∀ i, Rep (f i)) ∧
    ∀ᶠ t in F P, ∀ y ∈ x t, ∃ i, t.has i ∧ f i t = y := by
  obtain ⟨⟨I,d,v⟩,h⟩ := h
  refine ⟨I, fun i t => val t (v i),fun i => rv _,?_⟩
  filter_upwards [h] with t ht y hy
  rw [← ht,val,mvs] at hy
  obtain ⟨i,hi,_,e⟩ := hy
  exact ⟨i,hi,e⟩

lemma Rep.power (h : Rep x) :
    ∃ p : Pt P → V, Rep p ∧ ∀ᶠ t in F P, ∀ y, In t y → (y ∈ p t ↔ y ⊆ x t) := by
  obtain ⟨I,f,hf,hc⟩ := h.cover
  let u := fun (D : I → Set P) (t : Pt P) =>
    vs t (fun i => t.hit (D i) ∧ f i t ∈ x t) (fun i => f i t)
  have hu : ∀ D, Rep (u D) := fun D => rs (fun i =>
    (hitG (D i)).and ((hf i).mem h)) hf
  refine ⟨_, rs (fun _ => goodConst True) hu, allV ?_⟩
  intro n
  let D := fun i => forces (fun t => f i t ∈ val t n)
  filter_upwards [hc,see D,allS fun i => ((hf i).mem (rv n)).truth] with t ht hd he
  rw [mvs]
  constructor
  · rintro ⟨d,_,_,e⟩
    rw [← e]
    intro z hz
    obtain ⟨i,_,⟨_,hi⟩,rfl⟩ := mvs.mp hz
    exact hi
  intro hsub
  refine ⟨D,hd,trivial,ZFSet.ext fun z => ?_⟩
  rw [show u D t = _ from rfl, mvs]
  constructor
  · rintro ⟨i,hi,⟨he',_⟩,rfl⟩
    exact (he i hi).mpr he'
  intro hz
  obtain ⟨i,hi,rfl⟩ := ht z (hsub hz)
  exact ⟨i,hi,⟨(he i hi).mp hz,hsub hz⟩,rfl⟩

lemma Rep.union (h : Rep x) : Rep (fun t => ZFSet.sUnion (x t)) := by
  obtain ⟨I,f,hf,hc⟩ := h.cover
  choose J v hv hd using fun i => (hf i).cover
  let A := fun a : Sigma J => fun t => f a.1 t ∈ x t ∧ v a.1 a.2 t ∈ f a.1 t
  have ha : ∀ a, Good (A a) :=
    fun a => ((hf _).mem h).and ((hv _ _).mem (hf _))
  apply (rs ha (fun a => hv a.1 a.2)).congr
  filter_upwards [hc,allS hd,allS fun i => allS fun j : J i => see (Sigma.mk i j)] with t ht hu hs
  apply ZFSet.ext
  intro z
  rw [mvs,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨⟨i,j⟩,_,⟨hi,hj⟩,rfl⟩
    exact ⟨_,hi,hj⟩
  rintro ⟨y,hy,hz⟩
  obtain ⟨i,hi,rfl⟩ := ht y hy
  obtain ⟨j,hj,rfl⟩ := hu i hi z hz
  exact ⟨⟨i,j⟩,hs i hi j hj,⟨hy,hz⟩,rfl⟩

lemma Rep.sep (h : Rep x) {a : Pt P → V → Prop}
    (ha : ∀ y, Rep y → Good (fun t => a t (y t))) :
    Rep (fun t => (x t).sep (a t)) := by
  obtain ⟨I,f,hf,hc⟩ := h.cover
  apply (rs (fun i => ((hf i).mem h).and (ha _ (hf i))) hf).congr
  filter_upwards [hc] with t ht
  apply ZFSet.ext
  intro z
  rw [mvs,ZFSet.mem_sep]
  constructor
  · rintro ⟨i,_,e,rfl⟩
    exact e
  intro hz
  obtain ⟨i,hi,rfl⟩ := ht z hz.1
  exact ⟨i,hi,hz,rfl⟩

lemma Rep.repl (h : Rep x) {a : Pt P → V → V → Prop}
    (ha : ∀ u v, Rep u → Rep v → Good (fun t => a t (u t) (v t))) :
    ∀ᶠ t in F P, (∀ z ∈ x t, ∃! y, In t y ∧ a t z y) →
      ∃ b, In t b ∧ ∀ y, y ∈ b ↔ ∃ z ∈ x t, In t y ∧ a t z y := by
  obtain ⟨I,f,hf,hc⟩ := h.cover
  let R := fun i n t => a t (f i t) (val t n)
  let D := fun i (p : P) => ∃ n, forces (R i n) p
  have hw : ∀ i p, ∃ n, D i p → forces (R i n) p := by
    intro i p
    by_cases h' : D i p
    · obtain ⟨n,hn⟩ := h'
      exact ⟨n,fun _ => hn⟩
    exact ⟨.mk I (fun _ => ∅) (fun _ => .mk Empty Empty.elim Empty.elim),
      fun e => (h' e).elim⟩
  choose w hw using hw
  let v := fun b : I × P => fun t => val t (w b.1 b.2)
  have hb := rs (fun b : I × P => ((hf b.1).mem h).and
    (ha _ _ (hf b.1) (rv (w b.1 b.2)))) (fun b => rv (w b.1 b.2))
  have he : ∀ i, ∀ᶠ t in F P, (∃ y, In t y ∧ a t (f i t) y) →
      ∃ p, t.has p ∧ R i (w i p) t := by
    intro i
    have H : ∀ p, ∀ᶠ t in F P, D i p → p ∈ t.g → R i (w i p) t := by
      intro p
      by_cases d : D i p
      · exact (hw i p d).mono fun _ e _ => e
      exact Eventually.of_forall fun _ e => (d e).elim
    filter_upwards [allN fun n => (ha _ _ (hf i) (rv n)).truth, allS H] with t ht hu hy
    obtain ⟨_,⟨n,hn,rfl⟩,e⟩ := hy
    obtain ⟨p,hp,hh⟩ := (ht n hn).mp e
    exact ⟨p,t.sub p hp,hu p (t.sub p hp) ⟨n,hh⟩ hp⟩
  filter_upwards [hc, hb.ins, allS he, pairS (I := I) (J := P),
    allS fun b : I × P => (rv (w b.1 b.2)).ins] with t ht hu hm hs hk huniq
  refine ⟨_,hu,fun y => ?_⟩
  rw [mvs]
  constructor
  · rintro ⟨b,hb',⟨hz,hy⟩,rfl⟩
    exact ⟨_,hz,hk b hb',hy⟩
  rintro ⟨z,hz,hy⟩
  obtain ⟨i,hi,rfl⟩ := ht z hz
  obtain ⟨p,hp,hr⟩ := hm i hi ⟨y,hy⟩
  have hpair := (hs i p).mpr ⟨hi,hp⟩
  exact ⟨(i,p),hpair,⟨hz,hr⟩,(huniq _ hz).unique ⟨hk _ hpair,hr⟩ hy⟩


def First (s : I → Prop) (i : I) := s i ∧ ∀ j, s j → ¬ WellOrderingRel j i

lemma first_ex {s : I → Prop} (h : ∃ i, s i) : ∃ i, First s i :=
  (IsWellFounded.wf (r := WellOrderingRel)).has_min {i | s i} h

lemma first_eq {s : I → Prop} {i j} (h : First s i) (k : First s j) : i = j :=
  Std.Trichotomous.trichotomous (r := WellOrderingRel) i j (k.2 i h.1) (h.2 j k.1)

lemma first_good {a : I → Pt P → Prop} (ha : ∀ i, Good (a i)) (i : I) :
    Good (fun t => First (fun j => t.has j ∧ a j t) i) := by
  apply ((ha i).and (faS fun j => (ha j).imp (goodConst (¬ WellOrderingRel j i)))).congr
  filter_upwards [see i] with t hi
  simp [First,hi]

def graph (r : V → V → Prop) (f : V) :=
  ∀ z, z ∈ f ↔ ∃ x y, r x y ∧ ZFSet.pair x y = z

lemma graph_iff {r : V → V → Prop} {f : V} (h : graph r f) (x y : V) :
    ZFSet.pair x y ∈ f ↔ r x y := by
  rw [h]
  simp [ZFSet.pair_inj]

lemma graphRep {f : I → Pt P → V} {g : J → Pt P → V} {a : I → J → Pt P → Prop}
    (hf : ∀ i, Rep (f i)) (hg : ∀ i, Rep (g i)) (ha : ∀ i j, Good (a i j)) :
    ∃ b : Pt P → V, Rep b ∧ ∀ᶠ t in F P, graph (fun x y =>
      ∃ i j, t.has i ∧ t.has j ∧ a i j t ∧ f i t = x ∧ g j t = y) (b t) := by
  refine ⟨_, rs (fun p : I × J => ha p.1 p.2)
    (fun p => (hf p.1).op (hg p.2)),?_⟩
  filter_upwards [pairS (I := I) (J := J)] with t ht z
  rw [mvs]
  constructor
  · rintro ⟨⟨i,j⟩,h,h',rfl⟩
    exact ⟨_,_,⟨i,j,((ht i j).mp h).1,((ht i j).mp h).2,h',rfl,rfl⟩,rfl⟩
  rintro ⟨_,_,⟨i,j,hi,hj,a',rfl,rfl⟩,rfl⟩
  exact ⟨(i,j),(ht i j).mpr ⟨hi,hj⟩,a',rfl⟩

lemma Rep.ac (h : Rep x) :
    ∀ᶠ t in F P, (∀ z ∈ x t, ∃ y : V, y ∈ z) →
      ∃ f, In t f ∧ (∀ z ∈ f, ∃ a ∈ x t, ∃ b ∈ a, ZFSet.pair a b = z) ∧
        ∀ z ∈ x t, ∃! y, ZFSet.pair z y ∈ f := by
  obtain ⟨I,u,hu,hc⟩ := h.cover
  obtain ⟨J,v,hv,hd⟩ := h.union.cover
  obtain ⟨b,hb,he⟩ := graphRep hu hv (fun i j => ((hu i).mem h).and
    (first_good (fun k => (hv k).mem (hu i)) j))
  filter_upwards [hc,hd,hb.ins,he] with t ht hs hin hg hne
  refine ⟨_,hin,?_,?_⟩
  · intro z hz
    obtain ⟨_,_,⟨i,j,_,_,⟨hi,hj⟩,rfl,rfl⟩,rfl⟩ := (hg z).mp hz
    exact ⟨_,hi,_,hj.1.2,rfl⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := ht z hz
  obtain ⟨y,hy⟩ := hne _ hz
  obtain ⟨k,hk,rfl⟩ := hs y (ZFSet.mem_sUnion.mpr ⟨_,hz,hy⟩)
  obtain ⟨j,hj⟩ := first_ex (s := fun j => t.has j ∧ v j t ∈ u i t) ⟨k,hk,hy⟩
  refine ⟨v j t,(graph_iff hg _ _).mpr ⟨i,j,hi,hj.1.1,⟨hz,hj⟩,rfl,rfl⟩,?_⟩
  intro y hy
  obtain ⟨i',j',_,_,⟨_,hm⟩,e,rfl⟩ := (graph_iff hg _ _).mp hy
  rw [e] at hm
  rw [first_eq hm hj]

instance smallIn (t : Pt P) : Small.{0} {x // In t x} := by
  have hc : Countable {n : N P // t.kn n} :=
    (t.ct.preimage (f := Key.nm) (fun _ _ => Key.nm.inj)).to_subtype
  have : Countable {x // In t x} := Function.Surjective.countable
    (f := fun n : {n : N P // t.kn n} =>
      (⟨val t n.val,n.val,n.property,rfl⟩ : {x // In t x})) (by
        rintro ⟨x,n,hn,rfl⟩
        exact ⟨⟨n,hn⟩,rfl⟩)
  exact Countable.toSmall _

def M (t : Pt P) : Type := Shrink.{0} {x // In t x}
variable {t : Pt P}
def up (a : M t) : V := ((equivShrink.{0} {x // In t x}).symm a).val
lemma uin (a : M t) : In t (up a) := ((equivShrink.{0} {x // In t x}).symm a).property
lemma uinj : Function.Injective (up (t := t)) :=
  fun _ _ h => (equivShrink.{0} {x // In t x}).symm.injective (Subtype.ext h)
lemma down {z : V} (h : In t z) : ∃ a : M t, up a = z :=
  ⟨equivShrink.{0} _ ⟨z,h⟩,by simp [up]⟩
def E (a b : M t) := up a ∈ up b

local instance : Countable setLanguage.Symbols := by
  have : Subsingleton (Σ n, setLanguage.Relations n) := by
    constructor
    rintro ⟨n,h⟩ ⟨m,k⟩
    change SetRelation n at h
    change SetRelation m at k
    cases h
    cases k
    rfl
  have : IsEmpty (Σ n, setLanguage.Functions n) := ⟨fun h => Empty.elim h.2⟩
  infer_instance

open FirstOrder.Language
variable {n : ℕ}

def term (v : I → V) : setLanguage.Term I → V
  | .var i => v i
  | .func f _ => Empty.elim f

def sem (t : Pt P) (v : I → V) :
    ∀ {n}, setLanguage.BoundedFormula I n → (Fin n → V) → Prop
  | _, .falsum, _ => False
  | _, .equal a b, w => term (Sum.elim v w) a = term (Sum.elim v w) b
  | _, .rel .mem f, w => term (Sum.elim v w) (f 0) ∈ term (Sum.elim v w) (f 1)
  | _, .imp a b, w => sem t v a w → sem t v b w
  | _, .all a, w => ∀ x, In t x → sem t v a (Fin.snoc w x)

lemma sem_good (a : setLanguage.BoundedFormula I n) (v : Pt P → I → V)
    (w : Pt P → Fin n → V) (hv : ∀ i, Rep (fun t => v t i))
    (hw : ∀ i, Rep (fun t => w t i)) : Good (fun t => sem t (v t) a (w t)) := by
  have hr : ∀ {m} (w : Pt P → Fin m → V), (∀ i, Rep (fun t => w t i)) →
      ∀ b, Rep (fun t => term (Sum.elim (v t) (w t)) b) := by
    rintro m u hu (i|⟨f,_⟩)
    · cases i with
      | inl i => exact hv i
      | inr i => exact hu i
    exact Empty.elim f
  induction a with
  | falsum => exact goodConst _
  | equal b c => exact (hr w hw b).eq (hr w hw c)
  | @rel n l r f =>
    change SetRelation l at r
    cases r
    exact (hr w hw (f 0)).mem (hr w hw (f 1))
  | imp _ _ ih ik => exact (ih w hw).imp (ik w hw)
  | @all m b ih =>
    have h : Good (fun t => ∃ x, In t x ∧ ¬ sem t (v t) b (Fin.snoc (w t) x)) := by
      apply exV
      intro a
      apply Good.neg
      apply ih
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using rv a
      simpa using hw j
    apply h.neg.congr
    exact Eventually.of_forall fun t => by simp [sem]

lemma sem_iff (t : Pt P) (a : setLanguage.BoundedFormula I n)
    (v : I → M t) (w : Fin n → M t) :
    letI := interpretation (E (t := t))
    sem t (up ∘ v) a (up ∘ w) ↔ a.Realize v w := by
  let := interpretation (E (t := t))
  have hr : ∀ {m} (w : Fin m → M t) (b : setLanguage.Term (I ⊕ Fin m)),
      term (Sum.elim (up ∘ v) (up ∘ w)) b = up (b.realize (Sum.elim v w)) := by
    rintro m w (i|⟨f,_⟩)
    · cases i <;> rfl
    exact Empty.elim f
  induction a with
  | falsum => rfl
  | equal b c =>
    rw [sem,hr,hr,uinj.eq_iff]
    rfl
  | @rel n l r f =>
    change SetRelation l at r
    cases r
    rw [sem,hr,hr]
    rfl
  | imp _ _ ih ik => exact imp_congr (ih _) (ik _)
  | @all m b ih =>
    rw [sem,BoundedFormula.realize_all]
    have eq : ∀ z : M t, Fin.snoc (up ∘ w) (up z) = up ∘ Fin.snoc w z := by
      intro z
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    constructor
    · intro h z
      apply (ih _).mp
      rw [← eq]
      exact h _ (uin z)
    intro h z hz
    obtain ⟨q,rfl⟩ := down hz
    rw [eq]
    exact (ih _).mpr (h q)


lemma allVec {A : Pt P → (Fin n → V) → Prop}
    (h : ∀ v : Fin n → Pt P → V, (∀ i, Rep (v i)) →
      ∀ᶠ t in F P, A t (fun i => v i t)) :
    ∀ᶠ t in F P, ∀ v, (∀ i, In t (v i)) → A t v := by
  induction n with
  | zero =>
    filter_upwards [h Fin.elim0 (fun i => i.elim0)] with t ht v _
    convert ht using 1
  | succ n ih =>
    have H : ∀ᶠ t in F P, ∀ z, In t z → ∀ v : Fin n → V, (∀ i, In t (v i)) →
        A t (Fin.cons z v) := by
      apply allV
      intro a
      apply ih
      intro v hv
      have hr : ∀ i, Rep (Fin.cons (α := fun _ => Pt P → V) (fun t => val t a) v i) :=
        by intro i; cases i using Fin.cases <;> simp [rv,hv]
      filter_upwards [h _ hr] with t ht
      convert ht using 1
      funext i
      cases i using Fin.cases <;> simp
    filter_upwards [H] with t ht v hv
    convert ht (v 0) (hv 0) (fun i => v i.succ) (fun i => hv i.succ) using 1
    funext i; cases i using Fin.cases <;> simp

lemma defin {t : Pt P} (s : Set (Fin n → M t))
    (h : letI := interpretation (E (t := t))
         (univ : Set (M t)).Definable setLanguage s) :
    ∃ (m : ℕ) (φ : setLanguage.Formula (Fin m ⊕ Fin n)) (u : Fin m → M t),
      ∀ v, v ∈ s ↔ sem t (Sum.elim (up ∘ u) (up ∘ v)) φ default := by
  let := interpretation (E (t := t))
  obtain ⟨a,_,ha⟩ := definable_iff_finitely_definable.mp h
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp ha
  let e := Fintype.equivFin ↥(a : Set (M t))
  let u := fun i => (e.symm i).val
  refine ⟨_,φ.relabel (Sum.map e id),u,fun v => ?_⟩
  have he : Sum.elim (up ∘ u) (up ∘ v) = up ∘ Sum.elim u v := by
    funext i
    cases i <;> rfl
  rw [he,show (default : Fin 0 → V) = up ∘ (default : Fin 0 → M t)
    from Subsingleton.elim _ _, sem_iff]
  change φ.Realize (Sum.elim (↑) v) ↔ (φ.relabel _).Realize (Sum.elim u v)
  rw [Formula.realize_relabel]
  apply iff_of_eq; apply congrArg φ.Realize
  funext i
  cases i <;> simp [u]

lemma schemes : ∀ᶠ t in F P, Schemes (E (t := t)) := by
  let a := fun (t : Pt P) (m : ℕ) (φ : setLanguage.Formula (Fin m ⊕ Fin 1)) (u : Fin m → V)
    (z : V) => sem t (Sum.elim u (fun _ => z)) φ default
  let r := fun (t : Pt P) (m : ℕ) (φ : setLanguage.Formula (Fin m ⊕ Fin 2)) (u : Fin m → V)
    (z y : V) => sem t (Sum.elim u ![z,y]) φ default
  have H : ∀ᶠ t in F P, ∀ m φ u, (∀ i, In t (u i)) → ∀ x, In t x →
      In t (ZFSet.sep (a t m φ u) x) := by
    apply allC
    intro m
    apply allC
    intro φ
    apply allVec
    intro v hv
    apply allV
    intro b
    apply Rep.ins
    apply (rv b).sep
    intro z hz
    apply sem_good
    · rintro (i|i)
      · exact hv i
      exact hz
    exact fun i => i.elim0
  have K : ∀ᶠ t in F P, ∀ m φ u, (∀ i, In t (u i)) → ∀ x, In t x →
      (∀ z ∈ x, ∃! y, In t y ∧ r t m φ u z y) →
      ∃ b, In t b ∧ ∀ y, y ∈ b ↔ ∃ z ∈ x, In t y ∧ r t m φ u z y := by
    apply allC
    intro m
    apply allC
    intro φ
    apply allVec
    intro v hv
    apply allV
    intro b
    apply (rv b).repl
    intro z y hz hy
    apply sem_good
    · rintro (i|i)
      · exact hv i
      fin_cases i
      · exact hz
      exact hy
    exact fun i => i.elim0
  filter_upwards [H,K,transV] with t h k ht
  constructor
  · intro s hs x
    obtain ⟨m,φ,u,hu⟩ := defin {v : Fin 1 → M t | v 0 ∈ s} hs
    obtain ⟨b,hb⟩ := down (h m φ (up ∘ u) (fun _ => uin _) _ (uin x))
    refine ⟨b,fun z => ?_⟩
    unfold E
    rw [hb,ZFSet.mem_sep]
    exact and_congr_right fun _ => (hu (fun _ => z)).symm
  intro s hs x hx
  obtain ⟨m,φ,u,hu⟩ := defin {v : Fin 2 → M t | (v 0,v 1) ∈ s} hs
  have eq : ∀ z y : M t, (z,y) ∈ s ↔ r t m φ (up ∘ u) (up z) (up y) := by
    intro z y
    have eq' : up ∘ ![z,y] = ![up z,up y] := by funext i; fin_cases i <;> rfl
    have he := hu ![z,y]
    rw [eq'] at he
    exact he
  have hh : ∀ z ∈ up x, ∃! y, In t y ∧ r t m φ (up ∘ u) z y := by
    intro z hz
    obtain ⟨q,rfl⟩ := down (ht _ (uin x) _ hz)
    obtain ⟨y,hy,he⟩ := hx q hz
    refine ⟨_,⟨uin y,(eq _ _).mp hy⟩,?_⟩
    rintro b ⟨hb,hr⟩
    obtain ⟨c,rfl⟩ := down hb
    exact congrArg up (he c ((eq _ _).mpr hr))
  obtain ⟨b,hb,he⟩ := k m φ _ (fun _ => uin _) _ (uin x) hh
  obtain ⟨c,rfl⟩ := down hb
  refine ⟨c,fun y => ?_⟩
  unfold E
  rw [he]
  constructor
  · rintro ⟨z,hz,_,hr⟩
    obtain ⟨q,rfl⟩ := down (ht _ (uin x) _ hz)
    exact ⟨q,hz,(eq _ _).mpr hr⟩
  rintro ⟨z,hz,hr⟩
  exact ⟨_,hz,uin _,(eq _ _).mp hr⟩


structure Base (t : Pt P) : Prop where
  tr : ∀ x, In t x → ∀ y ∈ x, In t y
  two : ∀ x, In t x → ∀ y, In t y → In t {x,y}

lemma base : ∀ᶠ t in F P, Base t := by
  have H : ∀ᶠ t in F P, ∀ x, In t x → ∀ y, In t y → In t {x,y} := by
    apply allV
    intro a
    apply allV
    intro b
    exact ((rv a).two (rv b)).ins
  filter_upwards [transV,H] with t h k
  exact ⟨h,k⟩

namespace Base
variable (b : Base t)
include b

lemma sub {a c : M t} : SubsetOf E a c ↔ up a ⊆ up c := by
  constructor
  · intro h z hz
    obtain ⟨q,rfl⟩ := down (b.tr _ (uin a) _ hz)
    exact h q hz
  exact fun h _ e => h e

lemma pair {p a c : M t} : PairOf E p a c ↔ up p = {up a,up c} := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      obtain ⟨q,rfl⟩ := down (b.tr _ (uin p) _ hz)
      simpa only [uinj.eq_iff] using (h q).mp hz
    rintro (rfl|rfl)
    · exact (h a).mpr (.inl rfl)
    exact (h c).mpr (.inr rfl)
  intro h z
  unfold E
  rw [h,ZFSet.mem_pair,uinj.eq_iff,uinj.eq_iff]

lemma opair {p a c : M t} : OrderedPairOf E p a c ↔ up p = ZFSet.pair (up a) (up c) := by
  unfold OrderedPairOf
  simp only [b.pair]
  constructor
  · rintro ⟨s,u,h,k,e⟩
    rw [e,h,k,ZFSet.pair_eq_singleton,ZFSet.pair]
  intro h
  obtain ⟨s,hs⟩ := down (b.two _ (uin a) _ (uin a))
  obtain ⟨u,hu⟩ := down (b.two _ (uin a) _ (uin c))
  exact ⟨s,u,hs,hu,by rw [hs,hu,ZFSet.pair_eq_singleton,h,ZFSet.pair]⟩

lemma rel {r a c : M t} : Relates E r a c ↔ ZFSet.pair (up a) (up c) ∈ up r := by
  constructor
  · rintro ⟨p,hp,ha⟩
    rw [← b.opair.mp ha]
    exact hp
  intro h
  obtain ⟨p,hp⟩ := down (b.tr _ (uin r) _ h)
  exact ⟨p, by unfold E; rwa [hp], b.opair.mpr hp⟩

lemma ron {r a c : M t} (h : ∀ z ∈ up r, ∃ x ∈ up a, ∃ y ∈ up c, ZFSet.pair x y = z) :
    RelationOn E r a c := by
  intro p hp
  obtain ⟨x,hx,y,hy,eq⟩ := h _ hp
  obtain ⟨i,rfl⟩ := down (b.tr _ (uin a) _ hx)
  obtain ⟨j,rfl⟩ := down (b.tr _ (uin c) _ hy)
  exact ⟨i,j,hx,hy,b.opair.mpr eq.symm⟩

lemma inj {f a c : M t}
    (hr : ∀ z ∈ up f, ∃ x ∈ up a, ∃ y ∈ up c, ZFSet.pair x y = z)
    (ht : ∀ x ∈ up a, ∃ y ∈ up c, ZFSet.pair x y ∈ up f)
    (hu : ∀ x y z, ZFSet.pair x y ∈ up f → ZFSet.pair x z ∈ up f → y = z)
    (hi : ∀ x y z, ZFSet.pair x z ∈ up f → ZFSet.pair y z ∈ up f → x = y) :
    Injects E a c := by
  refine ⟨f,⟨b.ron hr,fun x hx => ?_⟩,fun x y z h k =>
    uinj (hi _ _ _ (b.rel.mp h) (b.rel.mp k))⟩
  obtain ⟨y,hy,he⟩ := ht _ hx
  obtain ⟨j,rfl⟩ := down (b.tr _ (uin c) _ hy)
  exact ⟨j,⟨hy,b.rel.mpr he⟩,fun z hz => uinj (hu _ _ _ (b.rel.mp hz.2) he)⟩

lemma union {a u : M t} (hu : up u = ZFSet.sUnion (up a)) : UnionOf E u a := by
  intro z
  unfold E
  rw [hu,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨i,rfl⟩ := down (b.tr _ (uin a) _ hx)
    exact ⟨i,hx,hz⟩
  rintro ⟨i,hx,hz⟩
  exact ⟨_,hx,hz⟩

end Base

lemma zfc : ∀ᶠ t in F P, ∀ w : M t, IsOmega E w → ModelsZFC (E (t := t)) := by
  have pow : ∀ᶠ t in F P, ∀ x, In t x → ∃ p, In t p ∧
      ∀ y, In t y → (y ∈ p ↔ y ⊆ x) := by
    apply allV
    intro a
    obtain ⟨p,hp,he⟩ := (rv a).power
    filter_upwards [hp.ins,he] with t h k
    exact ⟨_,h,k⟩
  have U : ∀ᶠ t in F P, ∀ x, In t x → In t (ZFSet.sUnion x) := by
    apply allV; intro a; exact (rv a).union.ins
  have A : ∀ᶠ t in F P, ∀ x, In t x → (∀ z ∈ x, ∃ y : V, y ∈ z) →
      ∃ f, In t f ∧ (∀ z ∈ f, ∃ a ∈ x, ∃ b ∈ a, ZFSet.pair a b = z) ∧
        ∀ z ∈ x, ∃! y, ZFSet.pair z y ∈ f := by
    apply allV; intro a; exact (rv a).ac
  filter_upwards [base,schemes,pow,U,A]
    with t b hs hp hu hc w hw
  refine ⟨?_,?_,?_,?_,?_,⟨w,hw.1⟩,?_,hs,?_⟩
  · intro a c h
    apply uinj
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨q,rfl⟩ := down (b.tr _ (uin a) _ hz)
      exact (h q).mp hz
    intro hz
    obtain ⟨q,rfl⟩ := down (b.tr _ (uin c) _ hz)
    exact (h q).mpr hz
  · obtain ⟨e,_,he⟩ := hw.1.1
    exact ⟨e,he⟩
  · intro a c
    obtain ⟨p,he⟩ := down (b.two _ (uin a) _ (uin c))
    exact ⟨p,b.pair.mpr he⟩
  · intro a
    obtain ⟨u,he⟩ := down (hu _ (uin a))
    exact ⟨u,b.union he⟩
  · intro a
    obtain ⟨p,hi,h⟩ := hp _ (uin a)
    obtain ⟨q,rfl⟩ := down hi
    exact ⟨q,fun c => (h _ (uin c)).trans b.sub.symm⟩
  · rintro a ⟨x,hx⟩
    have hne : up a ≠ ∅ := fun h => ZFSet.notMem_empty _ (h ▸ (show up x ∈ up a from hx))
    obtain ⟨z,hz,he⟩ := ZFSet.regularity _ hne
    obtain ⟨q,rfl⟩ := down (b.tr _ (uin a) _ hz)
    refine ⟨q,hz,fun y hy ha => ?_⟩
    have hm : up y ∈ up a ∩ up q := ZFSet.mem_inter.mpr ⟨ha,hy⟩
    rw [he] at hm
    exact ZFSet.notMem_empty _ hm
  intro a h
  obtain ⟨u,he⟩ := down (hu _ (uin a))
  have hn : ∀ z ∈ up a, ∃ y : V, y ∈ z := by
    intro z hz
    obtain ⟨i,rfl⟩ := down (b.tr _ (uin a) _ hz)
    obtain ⟨y,hy⟩ := h i hz
    exact ⟨_,hy⟩
  obtain ⟨f,hf,hr,ht⟩ := hc _ (uin a) hn
  obtain ⟨g,rfl⟩ := down hf
  refine ⟨u,g,b.union he,⟨b.ron ?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,eq⟩ := hr _ hz
    exact ⟨_,hi,_,by rw [he]; exact ZFSet.mem_sUnion.mpr ⟨_,hi,hj⟩,eq⟩
  · intro i hi
    obtain ⟨y,hy,huniq⟩ := ht _ hi
    obtain ⟨z,hz,q,hq,eq⟩ := hr _ hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    have hmem : q ∈ up u := by rw [he]; exact ZFSet.mem_sUnion.mpr ⟨_,hz,hq⟩
    obtain ⟨j,rfl⟩ := down (b.tr _ (uin u) _ hmem)
    exact ⟨j,⟨hmem,b.rel.mpr hy⟩,fun j' hj' => uinj (huniq _ (b.rel.mp hj'.2))⟩
  intro i j hij
  obtain ⟨z,_,q,hq,eq⟩ := hr _ (b.rel.mp hij)
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
  exact hq


lemma re : Rep (fun _ : Pt P => (∅ : V)) := by
  apply (rs (I := Empty) (a := fun _ _ => False) (f := fun _ _ => ∅)
    (fun _ => goodConst _) (fun i => i.elim)).congr
  exact Eventually.of_forall fun _ => ZFSet.ext fun z => by simp [mvs]

section Ord
variable [LinearOrder I] [WellFoundedLT I]

def idx (t : Pt P) : I → V :=
  wellFounded_lt.fix fun i rec =>
    vs t (fun j => j < i) fun j => if h : j < i then rec j h else ∅

lemma idx_def (i : I) : idx t i =
    vs t (fun j => j < i) (fun j => if _ : j < i then idx t j else ∅) := by
  unfold idx
  rw [WellFounded.fix_eq]

lemma midx {z : V} {i : I} :
    z ∈ idx t i ↔ ∃ j, t.has j ∧ j < i ∧ idx t j = z := by
  rw [idx_def i,mvs]
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj => by rw [dif_pos hj]

lemma idxInj {i j : I} (hi : t.has i) (hj : t.has j) (e : idx t i = idx t j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (ZFSet.mem_irrefl _ (midx.mpr ⟨i,hi,h,e⟩)).elim
  · exact h
  exact (ZFSet.mem_irrefl _ (midx.mpr ⟨j,hj,h,e.symm⟩)).elim

lemma ri (i : I) : Rep (fun t : Pt P => idx t i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let f := fun j t => if h : j < i then idx (P := P) t j else ∅
    have hf : ∀ j, Rep (f j) := by
      intro j
      by_cases he : j < i
      · simpa [f,he] using ih j he
      simpa [f,he] using re (P := P)
    apply (rs (fun j => goodConst (j < i)) hf).congr
    exact Eventually.of_forall fun t => by rw [idx_def i]

def seg (t : Pt P) (s : Set I) : V := vs t (· ∈ s) (idx t)
def full (t : Pt P) (I : Type) [LinearOrder I] [WellFoundedLT I] := seg t (univ : Set I)

lemma rseg (s : Set I) : Rep (fun t : Pt P => seg t s) :=
  rs (fun j => goodConst (j ∈ s)) ri

lemma rfull (I : Type) [LinearOrder I] [WellFoundedLT I] : Rep (fun t : Pt P => full t I) :=
  rseg univ

lemma mfull {z : V} : z ∈ full t I ↔ ∃ i : I, t.has i ∧ idx t i = z := by
  simp [full,seg,mvs]

lemma idx_eq_seg (i : I) : idx t i = seg t (Iio i) :=
  ZFSet.ext fun _ => midx.trans mvs.symm

lemma ord_full {a : M t} (ha : up a = full t I) : IsOrdinal E a := by
  constructor
  · intro z hz y hy
    unfold E at hz hy ⊢
    rw [ha,mfull] at hz ⊢
    obtain ⟨i,hi,ei⟩ := hz
    rw [←ei,midx] at hy
    obtain ⟨j,hj,_,ej⟩ := hy
    exact ⟨_,hj,ej⟩
  intro z hz y hy q hq
  unfold E at hz hy hq ⊢
  rw [ha,mfull] at hz
  obtain ⟨i,_,ei⟩ := hz
  rw [←ei,midx] at hy ⊢
  obtain ⟨j,_,hj,ej⟩ := hy
  rw [←ej,midx] at hq
  obtain ⟨k,hk,hkj,ek⟩ := hq
  exact ⟨_,hk,hkj.trans hj,ek⟩

end Ord

lemma omega_model : ∀ᶠ t in F P, ∃ w : M t, up w = full t ℕ ∧ IsOmega E w := by
  filter_upwards [base,(rfull ℕ).ins,allC fun n : ℕ => see (P := P) n] with t b hw h
  obtain ⟨w,ew⟩ := down hw
  have hv : ∀ n : ℕ, ∃ x : M t, up x = idx t n :=
    fun n => down (b.tr _ (uin w) _ (by rw [ew,mfull]; exact ⟨n,h n,rfl⟩))
  choose v he using hv
  have H : ∀ (n : ℕ) y, E y (v n) ↔ ∃ j < n, v j = y := by
    intro n y
    unfold E
    rw [he,midx]
    simp only [← he,uinj.eq_iff,h,true_and]
  have hs : ∀ (n : ℕ) y, E y (v (n+1)) ↔ E y (v n) ∨ y = v n := by
    intro n y
    rw [H,H]
    constructor
    · rintro ⟨j,hj,rfl⟩
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e|e
      · exact .inr (congrArg v e)
      exact .inl ⟨_,e,rfl⟩
    rintro (⟨j,hj,rfl⟩|rfl)
    · exact ⟨j,Nat.lt_succ_of_lt hj,rfl⟩
    exact ⟨n,lt_add_one _,rfl⟩
  have mw : ∀ y, E y w ↔ ∃ n, v n = y := by
    intro y
    unfold E
    rw [ew,mfull]
    simp only [← he,uinj.eq_iff,h,true_and]
  refine ⟨w,ew,⟨⟨v 0,(mw _).mpr ⟨0,rfl⟩,fun x => by simp [H]⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := (mw _).mp hx
    exact ⟨_,(mw _).mpr ⟨n+1,rfl⟩,hs n⟩
  rintro a ⟨⟨e,he',he0⟩,ha⟩ x hx
  obtain ⟨n,rfl⟩ := (mw _).mp hx
  have ext : ∀ x y : M t, (∀ z, E z x ↔ E z y) → x = y := by
    intro x y heq
    apply uinj
    exact le_antisymm (b.sub.mp fun z => (heq z).mp) (b.sub.mp fun z => (heq z).mpr)
  induction n with
  | zero =>
    rwa [ext (v 0) e (fun z => by simp [H,he0])]
  | succ n ih =>
    obtain ⟨u,hu,heq⟩ := ha _ (ih ((mw _).mpr ⟨n,rfl⟩))
    rwa [ext (v (n+1)) u (fun z => (hs n z).trans (heq z).symm)]

def Clash (P I J : Type) [Preorder P] (R : I → I → Pt P → Prop) :=
  ∀ (p : I → P) (c : I → J), ∃ i k q, i ≠ k ∧ c i = c k ∧ p i ≤ q ∧ p k ≤ q ∧ forces (R i k) q

lemma collision {R : I → I → Pt P → Prop} (c : Clash P I J R) (hr : ∀ i k, Good (R i k))
    {a : I → J → Pt P → Prop} (ha : ∀ i j, Good (a i j)) :
    ∀ᶠ t in F P, (∀ i : I, t.has i → ∃ j : J, t.has j ∧ a i j t) →
      ∃ i, t.has i ∧ ∃ k, t.has k ∧ ∃ j, t.has j ∧
        ((i ≠ k ∧ R i k t) ∧ a i j t ∧ a k j t) := by
  let B := fun t : Pt P => (∀ i : I, t.has i → ∃ j : J, t.has j ∧ a i j t) ∧
    ¬ ∃ i, t.has i ∧ ∃ k, t.has k ∧ ∃ j, t.has j ∧
        ((i ≠ k ∧ R i k t) ∧ a i j t ∧ a k j t)
  have h : Good B := (faS fun i => exS (ha i)).and (exS fun i => exS fun k => exS fun j =>
    ((goodConst (i ≠ k)).and (hr i k)).and ((ha i j).and (ha k j))).neg
  filter_upwards [h.truth] with t ht htot
  by_contra hn
  obtain ⟨p,_,hp⟩ := ht.mp ⟨htot,hn⟩
  change forces B p at hp
  have he : ∀ i, ∃ (q : P) (j : J), p ≤ q ∧ forces (a i j) q := by
    intro i
    obtain ⟨s,hps,hs,hsi,ht'⟩ := possible p
      (hp.and ((see i).and (allS fun j => (ha i j).truth)))
    obtain ⟨j,hj,hh⟩ := (hs hps).1 i hsi
    obtain ⟨r,hr',he'⟩ := (ht' j hj).mp hh
    obtain ⟨q,_,a',b⟩ := s.dir p hps r hr'
    exact ⟨q,j,a',stronger he' b⟩
  choose u v hu hv using he
  obtain ⟨i,k,q,hik,hv',hi,hk,hq⟩ := c u v
  have hk' := stronger (hv k) hk
  rw [← hv'] at hk'
  obtain ⟨s,hqs,hs,heq,h1,h2,si,sk,sj⟩ := possible q
    ((stronger hp ((hu i).trans hi)).and (hq.and ((stronger (hv i) hi).and
      (hk'.and ((see i).and ((see k).and (see (v i))))))))
  exact (hs hqs).2 ⟨i,si,k,sk,v i,sj,⟨hik,heq hqs⟩,h1 hqs,h2 hqs⟩

section Cards
variable [LinearOrder I] [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]

lemma noninj (c : Clash P I J (fun _ _ _ => True)) (f : I → Pt P → V)
    (hf : ∀ i, Rep (f i)) (hi : ∀ᶠ t in F P,
      ∀ i k, t.has i → t.has k → f i t = f k t → i = k) :
    ∀ᶠ t in F P, ∀ a b : M t, (∀ i, t.has i → f i t ∈ up a) →
      up b = full t J → ¬ Injects E a b := by
  have h : ∀ᶠ t in F P, ∀ u, In t u →
      (∀ i, t.has i → ∃ j : J, t.has j ∧ ZFSet.pair (f i t) (idx t j) ∈ u) →
      ∃ i, t.has i ∧ ∃ k, t.has k ∧ ∃ j : J, t.has j ∧ ((i ≠ k ∧ True) ∧
        ZFSet.pair (f i t) (idx t j) ∈ u ∧ ZFSet.pair (f k t) (idx t j) ∈ u) := by
    apply allV
    intro n
    exact collision c (fun _ _ => goodConst _) (fun i j => ((hf i).op (ri j)).mem (rv n))
  filter_upwards [base,h,hi] with t bt ht hin a b ha hb hij
  obtain ⟨g,⟨_,hg⟩,hu⟩ := hij
  have H : ∀ i, t.has i → ∃ j : J, t.has j ∧ ZFSet.pair (f i t) (idx t j) ∈ up g := by
    intro i hs
    obtain ⟨x,hx⟩ := down (bt.tr _ (uin a) _ (ha i hs))
    obtain ⟨y,⟨hy,hr⟩,_⟩ := hg x (by unfold E; rw [hx]; exact ha i hs)
    unfold E at hy
    rw [hb,mfull] at hy
    obtain ⟨j,hj,he⟩ := hy
    exact ⟨j,hj,by rw [← hx,he]; exact bt.rel.mp hr⟩
  obtain ⟨i,hsi,k,hsk,j,hsj,⟨hne,_⟩,h1,h2⟩ := ht _ (uin g) H
  obtain ⟨x,hx⟩ := down (bt.tr _ (uin a) _ (ha i hsi))
  obtain ⟨y,hy⟩ := down (bt.tr _ (uin a) _ (ha k hsk))
  obtain ⟨z,hz⟩ := down (bt.tr _ (uin b) (idx t j) (by rw [hb,mfull]; exact ⟨j,hsj,rfl⟩))
  rw [← hx,← hz] at h1
  rw [← hy,← hz] at h2
  exact hne (hin i k hsi hsk (hx.symm.trans
    ((congrArg up (hu x y z (bt.rel.mpr h1) (bt.rel.mpr h2))).trans hy)))

lemma segInj (s : Set I) (e : s ↪ J) : ∀ᶠ t in F P,
    ∀ a b : M t, up a = seg t s → up b = full t J → Injects E a b := by
  have hr := rs (fun _ : s => goodConst (P := P) True)
    (fun i => (ri i.val).op (ri (e i)))
  have H : ∀ᶠ t in F P, ∀ i : I, t.has i → ∀ h : i ∈ s, t.has (⟨i,h⟩ : s) :=
    by
      apply allS
      intro i
      by_cases h : i ∈ s
      · filter_upwards [see (P := P) (⟨i,h⟩ : s)] with t ht _
        exact ht
      exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [base,hr.ins,H,allS fun i : s => (see i.val).and (see (e i))]
    with t bt hf ht hu a b ha hb
  obtain ⟨f,ef⟩ := down hf
  have he : ∀ x y, ZFSet.pair x y ∈ up f ↔ ∃ i : s, t.has i ∧
      idx t i.val = x ∧ idx t (e i) = y := by
    intro x y
    rw [ef,mvs]
    simp [ZFSet.pair_inj]
  apply bt.inj (f := f)
  · intro z hz
    rw [ef,mvs] at hz
    obtain ⟨i,hi,_,rfl⟩ := hz
    rw [ha,hb]
    exact ⟨_,mvs.mpr ⟨i.val,(hu i hi).1,i.property,rfl⟩,_,mfull.mpr
      ⟨_,(hu i hi).2,rfl⟩,rfl⟩
  · intro x hx
    rw [ha,seg,mvs] at hx
    obtain ⟨i,hi,hs,rfl⟩ := hx
    have h := ht i hi hs
    rw [hb]
    exact ⟨_,mfull.mpr ⟨_,(hu _ h).2,rfl⟩,(he _ _).mpr ⟨_,h,rfl,rfl⟩⟩
  · intro x y z hy hz
    obtain ⟨i,hi,rfl,rfl⟩ := (he _ _).mp hy
    obtain ⟨j,hj,hij,rfl⟩ := (he _ _).mp hz
    rw [show j = i from Subtype.ext (idxInj (hu _ hj).1 (hu _ hi).1 hij)]
  intro x y z hx hy
  obtain ⟨i,hi,rfl,rfl⟩ := (he _ _).mp hx
  obtain ⟨j,hj,rfl,hij⟩ := (he _ _).mp hy
  rw [e.injective (idxInj (hu _ hj).2 (hu _ hi).2 hij)]

lemma nextCard (c : Clash P I J (fun _ _ _ => True)) (h : ∀ i : I, Nonempty (↥(Iio i) ↪ J)) :
    ∀ᶠ t in F P, ∀ a b : M t, up a = full t J → up b = full t I → NextCardinal E a b := by
  filter_upwards [noninj c (fun i t => idx t i) ri
    (Eventually.of_forall fun _ _ _ hi hj => idxInj hi hj),
    allS fun i => segInj (P := P) (Iio i) (h i).some] with t ht hu a b ha hb
  refine ⟨ord_full hb,ht b a (fun i hi => by rw [hb,mfull]; exact ⟨i,hi,rfl⟩) ha,?_⟩
  intro z hz
  unfold E at hz
  rw [hb,mfull] at hz
  obtain ⟨i,hi,he⟩ := hz
  exact hu i hi z a (he.symm.trans (idx_eq_seg i)) ha

end Cards

open Cardinal
open scoped Cardinal

abbrev Y := (succ ℵ₀ : Cardinal.{0}).ord.ToType
abbrev X := (succ (succ ℵ₀) : Cardinal.{0}).ord.ToType
abbrev T := Fin 3
abbrev W := X ×ₗ T
abbrev C := X × ℕ

structure Q where
  s : Finset X
  d : Finset C
  l : C → X → T → Prop
  mono : ∀ c x i j, i ≤ j → l c x i → l c x j

namespace Q
variable {p q r : Q} {x y z : X} {c : C}

def edge (p : Q) (x y : X) : Prop :=
  x < y ∧ ∀ c ∈ p.d, y ≤ c.1 → p.l c x 2 → p.l c y 0

lemma tr (h : p.edge x y) (k : p.edge y z) : p.edge x z :=
  ⟨h.1.trans k.1,fun c hc hz hx => k.2 c hc hz (p.mono _ _ 0 2 (by decide)
    (h.2 c hc (k.1.le.trans hz) hx))⟩

structure Ext (p q : Q) : Prop where
  s : p.s ⊆ q.s
  d : p.d ⊆ q.d
  old : ∀ c ∈ p.d, ∀ x ∈ p.s, ∀ i, q.l c x i ↔ p.l c x i
  edges : ∀ x ∈ p.s, ∀ y ∈ p.s, p.edge x y → q.edge x y

instance : Preorder Q where
  le := Ext
  le_refl _ := ⟨fun _ h => h,fun _ h => h,fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ h => h⟩
  le_trans _ _ _ h k := ⟨fun _ ha => k.s (h.s ha),fun _ ha => k.d (h.d ha),
    fun c hc x hx i => (k.old _ (h.d hc) _ (h.s hx) i).trans (h.old _ hc _ hx i),
    fun x hx y hy e => k.edges _ (h.s hx) _ (h.s hy) (h.edges _ hx _ hy e)⟩

def add (p : Q) (x : X) : Q := {p with s := insert x p.s}
lemma adds (p : Q) (x : X) : p ≤ p.add x :=
  ⟨Finset.subset_insert _ _,fun _ h => h,fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ h => h⟩

structure Match (p q : Q) : Prop where
  lab : ∀ c ∈ p.d, c ∈ q.d → ∀ x ∈ p.s, x ∈ q.s → ∀ i, p.l c x i ↔ q.l c x i
  ed : ∀ x ∈ p.s, x ∈ q.s → ∀ y ∈ p.s, y ∈ q.s → (p.edge x y ↔ q.edge x y)

lemma Match.symm (h : Match p q) : Match q p :=
  ⟨fun c hc hd x hx hy i => (h.lab c hd hc x hy hx i).symm,
    fun x hx hx' y hy hy' => (h.ed x hx' hx y hy' hy).symm⟩

def stretch (p q : Q) (c : C) (x : X) (i : T) :=
  if x ∈ p.s then p.l c x i else ∃ a ∈ p.s, a ∈ q.s ∧ q.edge a x ∧ p.l c a 2

lemma stretch_mono (p q : Q) (c : C) (x : X) (i j : T) (h : i ≤ j) :
    p.stretch q c x i → p.stretch q c x j := by
  unfold stretch
  split
  · exact p.mono c x i j h
  exact id

lemma stretch_old (hx : x ∈ p.s) (q : Q) (c : C) (i : T) :
    p.stretch q c x i ↔ p.l c x i := by simp [stretch,hx]

lemma stretch_edge (h : Match p q) (hc : c ∈ p.d)
    (he : q.edge x y) (hyc : y ≤ c.1) (hx : x ∈ q.s) (hy : y ∈ q.s)
    (hl : p.stretch q c x 2) : p.stretch q c y 0 := by
  have H : ∃ a ∈ p.s, a ∈ q.s ∧ q.edge a y ∧ p.l c a 2 := by
    unfold stretch at hl
    split at hl
    · exact ⟨x,by assumption,hx,he,hl⟩
    obtain ⟨a,ha,hb,he',hl'⟩ := hl
    exact ⟨a,ha,hb,tr he' he,hl'⟩
  unfold stretch
  split
  · rename_i hy'
    obtain ⟨a,ha,hb,he',hl'⟩ := H
    exact ((h.ed _ ha hb _ hy' hy).mpr he').2 c hc hyc hl'
  exact H

def join (p q : Q) : Q where
  s := p.s ∪ q.s
  d := p.d ∪ q.d
  l := fun c x i => if c ∈ p.d then
    (if c ∈ q.d then if x ∈ p.s then p.l c x i else q.l c x i else p.stretch q c x i)
    else q.stretch p c x i
  mono := by
    intro c x i j e
    split
    · split
      · split
        · exact p.mono _ _ _ _ e
        exact q.mono _ _ _ _ e
      exact stretch_mono _ _ _ _ _ _ e
    exact stretch_mono _ _ _ _ _ _ e

lemma left (p q : Q) (hc : c ∈ p.d) (hx : x ∈ p.s) (i : T) :
    (p.join q).l c x i ↔ p.l c x i := by simp [join,hc,hx,stretch]

lemma right (h : Match p q) (hc : c ∈ q.d) (hx : x ∈ q.s) (i : T) :
    (p.join q).l c x i ↔ q.l c x i := by
  by_cases hc' : c ∈ p.d
  · by_cases hx' : x ∈ p.s
    · simpa [join,hc,hc',hx'] using h.lab c hc' hc x hx' hx i
    simp [join,hc,hc',hx']
  simp [join,hc',stretch,hx]

lemma join_left (h : Match p q) : p ≤ p.join q := by
  refine ⟨Finset.subset_union_left,Finset.subset_union_left,
    fun _ hc _ hx i => left p q hc hx i,?_⟩
  intro x hx y hy he
  refine ⟨he.1,?_⟩
  intro c hc hyc hl
  by_cases hd : c ∈ p.d
  · exact (left p q hd hy 0).mpr (he.2 _ hd hyc ((left p q hd hx 2).mp hl))
  have hd' := (Finset.mem_union.mp hc).resolve_left hd
  simp only [join,if_neg hd] at hl ⊢
  exact stretch_edge h.symm hd' he hyc hx hy hl

lemma join_right (h : Match p q) : q ≤ p.join q := by
  refine ⟨Finset.subset_union_right,Finset.subset_union_right,
    fun _ hc _ hx i => right h hc hx i,?_⟩
  intro x hx y hy he
  refine ⟨he.1,?_⟩
  intro c hc hyc hl
  by_cases hd : c ∈ q.d
  · exact (right h hd hy 0).mpr (he.2 _ hd hyc ((right h hd hx 2).mp hl))
  have hd' := (Finset.mem_union.mp hc).resolve_right hd
  simp only [join,if_neg hd,if_pos hd'] at hl ⊢
  exact stretch_edge h hd' he hyc hx hy hl

lemma cross (h : Match p q) (hx : x ∉ q.s) (hy : y ∈ q.s) (e : x < y)
    (cut : ∀ c ∈ p.d, c.1 < y)
    (pr : ∀ a ∈ p.s, a ∈ q.s → p.edge a x → q.edge a y) :
    (p.join q).edge x y := by
  refine ⟨e,?_⟩
  intro c hc hyc hl
  have hd : c ∉ p.d := fun hc' => (cut c hc').not_ge hyc
  have hd' := (Finset.mem_union.mp hc).resolve_left hd
  simp only [join,if_neg hd,stretch,if_neg hx] at hl
  obtain ⟨a,ha,hb,he,hl⟩ := hl
  exact (right h hd' hy _).mpr ((pr a hb ha he).2 c hd' hyc hl)

end Q

section Thin
variable {κ : Cardinal.{0}} {s u : Set I}

lemma fewUnion (h : ℵ₀ ≤ κ) (a : #s ≤ κ) (b : #u ≤ κ) : #(s ∪ u : Set I) ≤ κ :=
  (mk_union_le _ _).trans ((add_le_add a b).trans_eq (add_eq_self h))

lemma fewMany (h : ℵ₀ ≤ κ) (f : J → Set I) (a : #J ≤ κ) (b : ∀ j, #(f j) ≤ κ) :
    #(⋃ j, f j) ≤ κ :=
  (mk_iUnion_le _).trans ((mul_le_mul' a (ciSup_le' b)).trans_eq (mul_eq_self h))

lemma thin (h : ℵ₀ ≤ κ) (hs : κ < #s) (f : I → J) (a : #J ≤ κ) :
    ∃ u ⊆ s, κ < #u ∧ ∀ i ∈ u, ∀ j ∈ u, f i = f j := by
  let g := fun j => {i ∈ s | f i = j}
  have : ∃ j, κ < #(g j) := by
    by_contra! he
    exact hs.not_ge ((mk_le_mk_of_subset (t := ⋃ j, g j)
      (fun i hi => mem_iUnion.mpr ⟨f i,hi,rfl⟩)).trans (fewMany h g a he))
  obtain ⟨j,hj⟩ := this
  exact ⟨g j,fun _ hi => hi.1,hj,fun _ hi _ hk => hi.2.trans hk.2.symm⟩

lemma rootBound (n : ℕ) (hs : κ < #s) (f : I → Finset J)
    (hn : ∀ i ∈ s, (f i).card ≤ n) :
    ∃ u ⊆ s, κ < #u ∧ ∃ r : Finset J, ∀ x ∉ r, #{i ∈ u | x ∈ f i} ≤ κ := by
  induction n generalizing s f with
  | zero =>
    refine ⟨s,Subset.rfl,hs,∅,fun x _ => ?_⟩
    have he : {i ∈ s | x ∈ f i} = ∅ := by
      ext i
      simp only [mem_ofPred_eq,notMem_empty,iff_false]
      exact fun ⟨a,b⟩ => (Finset.card_pos.mpr ⟨_,b⟩).not_ge (hn _ a)
    rw [he,mk_eq_zero ↥(∅ : Set I)]
    exact zero_le
  | succ n ih =>
    by_cases a : ∀ x, #{i ∈ s | x ∈ f i} ≤ κ
    · exact ⟨s,Subset.rfl,hs,∅,fun x _ => a x⟩
    push Not at a
    obtain ⟨x,hx⟩ := a
    obtain ⟨u,hu,he,r,hr⟩ := ih hx (fun i => (f i).erase x) (by
      intro i hi
      rw [Finset.card_erase_of_mem hi.2]
      exact Nat.sub_le_iff_le_add.mpr (hn i hi.1))
    refine ⟨u,fun _ ha => (hu ha).1,he,insert x r,?_⟩
    intro y hy
    simp only [Finset.mem_insert,not_or] at hy
    simpa [hy.1] using hr y hy.2

lemma roots (h : ℵ₀ ≤ κ) (hs : κ < #s) (f : I → Finset J) :
    ∃ u ⊆ s, κ < #u ∧ ∃ r : Finset J, ∀ i, ∃ bad : Set I, #bad ≤ κ ∧
      ∀ k ∈ u, k ∉ bad → ∀ x ∈ f i, x ∈ f k → x ∈ r := by
  obtain ⟨s',hsub,hs',he⟩ := thin h hs (fun i => (f i).card) (mk_le_aleph0.trans h)
  have ne : s'.Nonempty := by
    by_contra he'
    rw [not_nonempty_iff_eq_empty.mp he',mk_eq_zero ↥(∅ : Set I)] at hs'
    exact (not_lt_of_ge zero_le hs')
  obtain ⟨j,hj⟩ := ne
  obtain ⟨u,hu,hb,r,hr⟩ := rootBound (f j).card hs' f (fun i hi => (he i hi j hj).le)
  refine ⟨u,hu.trans hsub,hb,r,fun i => ?_⟩
  let d := f i \ r
  let g := fun x : d => {k ∈ u | x.val ∈ f k}
  refine ⟨⋃ x, g x,fewMany h g (mk_le_aleph0.trans h)
    (fun x => hr _ (Finset.mem_sdiff.mp x.property).2),?_⟩
  intro k hk hbad x hx hx'
  by_contra hn
  exact hbad (mem_iUnion.mpr ⟨⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩⟩,hk,hx'⟩)

lemma twins (h : ℵ₀ ≤ κ) (hs : κ < #I) (p : I → Q) (w : I → X)
    (f : I → J) (a : #J ≤ κ) (bad : I → Set I) (hb : ∀ i, #(bad i) ≤ κ)
    (flag : Prop) (own : ∀ i, w i ∈ (p i).s ∨ flag)
    (avoid : ∀ s : Finset X, ∃ u : Set I, #u ≤ κ ∧ ∀ i ∉ u, w i ∉ s ∨ flag) :
    ∃ i k, k ∉ bad i ∧ f i = f k ∧ (p i).Match (p k) ∧
      (w i ∉ (p k).s ∨ flag) ∧
      ∀ x ∈ (p i).s, x ∈ (p k).s → (p i).edge x (w i) → (p k).edge x (w k) := by
  obtain ⟨u,_,hu,s,hs'⟩ := roots h (s := univ) (by rwa [mk_univ]) (fun i => (p i).s)
  obtain ⟨v,hv,hv',d,hd⟩ := roots h hu (fun i => (p i).d)
  obtain ⟨b,hb',hbig,he⟩ := thin h hv' f a
  let pat := fun i => ((fun (c : d) (x : s) (l : T) => decide ((p i).l c x l)),
    (fun (x y : s) => decide ((p i).edge x y)), (fun (x : s) => decide ((p i).edge x (w i))))
  obtain ⟨z,hz,hz',hzp⟩ := thin h hbig pat (mk_le_aleph0.trans h)
  obtain ⟨exc,hex,ha⟩ := avoid s
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ z, i ∉ exc := by
    by_contra! he'
    exact hz'.not_ge ((mk_le_mk_of_subset he').trans hex)
  obtain ⟨r,hr,hr'⟩ := hs' i
  obtain ⟨l,hl,hl'⟩ := hd i
  obtain ⟨k,hk,hk'⟩ : ∃ k ∈ z, k ∉ bad i ∪ r ∪ l := by
    by_contra! he'
    exact hz'.not_ge ((mk_le_mk_of_subset he').trans (fewUnion h (fewUnion h (hb i) hr) hl))
  simp only [mem_union,not_or] at hk'
  have hvk := hb' (hz hk)
  have sf := hr' k (hv hvk) hk'.1.2
  have df := hl' k hvk hk'.2
  have hp := hzp i hi k hk
  simp only [pat,Prod.mk.injEq] at hp
  refine ⟨i,k,hk'.1.1,he i (hz hi) k (hz hk),⟨?_,?_⟩,?_,?_⟩
  · intro c h1 h2 x h3 h4 j
    simpa using congrFun (congrFun (congrFun hp.1 ⟨c,df c h1 h2⟩) ⟨x,sf x h3 h4⟩) j
  · intro x h1 h2 y h3 h4
    simpa using congrFun (congrFun hp.2.1 ⟨x,sf x h1 h2⟩) ⟨y,sf y h3 h4⟩
  · rcases ha i hi' with h'|h'
    · by_cases hiw : w i ∈ (p i).s
      · exact .inl fun hh => h' (sf _ hiw hh)
      exact .inr ((own i).resolve_left hiw)
    exact .inr h'
  · intro x h1 h2
    have eq : (p i).edge x (w i) ↔ (p k).edge x (w k) := by
      simpa using congrFun hp.2.2 ⟨x,sf x h1 h2⟩
    exact eq.mp

end Thin

lemma xSize : #X = succ (succ ℵ₀) := mk_ord_toType _
lemma ySize : #Y = succ ℵ₀ := mk_ord_toType _
lemma unX : ℵ₀ ≤ #X := by rw [xSize]; exact (le_succ _).trans (le_succ _)

lemma initial (i : X) : #(Iic i) ≤ succ ℵ₀ := by
  have h := mk_Iic_lt i (by rw [xSize]; exact (Ordinal.type_toType _).symm) unX
  rw [xSize] at h
  exact le_of_lt_succ h

lemma ybound (i : Y) : Nonempty (↥(Iio i) ↪ ℕ) := by
  change #(Iio i) ≤ #ℕ
  have h := mk_Iio_lt i (by rw [ySize]; exact (Ordinal.type_toType _).symm)
  rw [ySize] at h
  rw [mk_nat]
  exact le_of_lt_succ h

abbrev blk (i : W) := (ofLex i).1
abbrev lvl (i : W) := (ofLex i).2
def pt (i : X) (a : T) : W := toLex (i,a)

lemma blk_le {x y : W} (h : x < y) : blk x ≤ blk y :=
  (Prod.Lex.lt_iff.mp h).elim (fun e => e.le) fun e => e.1.le

lemma wbound (i : W) : Nonempty (↥(Iio i) ↪ Y) := by
  let f := fun j : Iio i => ((⟨blk j.val,blk_le j.property⟩ : Iic (blk i)),lvl j.val)
  have hf : Function.Injective f := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ he
    apply Subtype.ext
    have e₁ := congrArg Subtype.val (congrArg Prod.fst he)
    have e₂ := congrArg Prod.snd he
    exact ofLex.injective (Prod.ext e₁ e₂)
  change #(Iio i) ≤ #Y
  apply (mk_le_of_injective hf).trans
  rw [mk_prod,lift_id,lift_id,ySize]
  exact (mul_le_mul' (initial _) (mk_le_aleph0.trans (le_succ _))).trans_eq
    (mul_eq_self (le_succ _))

lemma ccc (I J : Type) (h : ℵ₀ ≤ #J) (e : #J < #I) :
    Clash Q I J (fun _ _ _ => True) := by
  intro p c
  obtain ⟨x⟩ : Nonempty X := Cardinal.nonempty_ord_toType (ne_of_gt (zero_le.trans_lt (lt_succ _)))
  obtain ⟨i,k,hk,he,m,_⟩ := twins h e p (fun _ => x) c le_rfl (fun i => {i})
    (fun i => mk_le_aleph0.trans h) True (fun _ => Or.inr trivial)
    (fun _ => ⟨∅,by simp,fun _ _ => Or.inr trivial⟩)
  exact ⟨i,k,_,fun e => hk (mem_singleton_iff.mpr e.symm),he,
    Q.join_left m,Q.join_right m,Eventually.of_forall fun _ _ => trivial⟩

def edge (i j : X) (t : Pt Q) :=
  t.hit {p | i ∈ p.s ∧ j ∈ p.s ∧ p.edge i j}

lemma clash : Clash Q X ℕ edge := by
  intro p c
  let u := fun i => (p i).add i
  let B := fun i => Iic i ∪ ⋃ a : (u i).d, Iic a.val.1
  have hb : ∀ i, #(B i) ≤ succ ℵ₀ := fun i =>
    fewUnion (le_succ _) (initial i)
      (fewMany (le_succ _) _ (mk_le_aleph0.trans (le_succ _)) (fun a => initial a.val.1))
  obtain ⟨i,k,hk,he,m,hi,pr⟩ := twins (le_succ ℵ₀) (by rw [xSize]; exact lt_succ _)
    u id c (mk_le_aleph0.trans (le_succ _)) B hb False
    (fun i => Or.inl (Finset.mem_insert_self _ _)) (fun s =>
      ⟨↑s,mk_le_aleph0.trans (le_succ _),fun _ h => .inl h⟩)
  have h : i < k := lt_of_not_ge fun he => hk (.inl he)
  have hd : ∀ a ∈ (u i).d, a.1 < k := fun a ha =>
    lt_of_not_ge fun he => hk (.inr (mem_iUnion.mpr ⟨⟨a,ha⟩,he⟩))
  have h₁ : i ∈ (u i).s := Finset.mem_insert_self _ _
  have h₂ : k ∈ (u k).s := Finset.mem_insert_self _ _
  refine ⟨i,k,_,h.ne,he,le_trans (Q.adds _ _) (Q.join_left m),
    le_trans (Q.adds _ _) (Q.join_right m),?_⟩
  exact Eventually.of_forall fun t ht => ⟨_,ht,Finset.mem_union_left _ h₁,
    Finset.mem_union_right _ h₂,Q.cross m (hi.resolve_right id) h₂ h hd pr⟩

def po (x y : W) (t : Pt Q) :=
  (blk x = blk y ∧ lvl x ≤ lvl y) ∨ edge (blk x) (blk y) t

lemma poGood (x y : W) : Good (po x y) :=
  (goodConst _).or (hitG _)

lemma po_le {x y : W} {t : Pt Q} (h : po x y t) : x ≤ y := by
  rw [Prod.Lex.le_iff]
  rcases h with h|⟨_,_,_,_,e⟩
  · exact .inr h
  exact .inl e.1

lemma po_trans {x y z : W} {t : Pt Q} (h : po x y t) (k : po y z t) : po x z t := by
  rcases h with ⟨e,a⟩|h <;> rcases k with ⟨d,b⟩|k
  · exact .inl ⟨e.trans d,a.trans b⟩
  · exact .inr (by rwa [e])
  · exact .inr (by rwa [← d])
  obtain ⟨p,hp,hx,hy,he⟩ := h
  obtain ⟨q,hq,hy',hz,hf⟩ := k
  obtain ⟨r,hr,u,v⟩ := t.dir p hp q hq
  change Q.Ext p r at u
  change Q.Ext q r at v
  exact .inr ⟨r,hr,u.s hx,v.s hz,Q.tr (u.edges _ hx _ hy he) (v.edges _ hy' _ hz hf)⟩

def bit (c : C) (x : W) (t : Pt Q) :=
  t.hit {p | c ∈ p.d ∧ blk x ∈ p.s ∧ p.l c (blk x) (lvl x)}

lemma bitGood (c : C) (x : W) : Good (bit c x) := hitG _

lemma bit_mono {t : Pt Q} {c : C} {x y : W} (h : po x y t) (hc : blk y ≤ c.1)
    (hb : bit c x t) : bit c y t := by
  obtain ⟨p,hp,hd,hx,hl⟩ := hb
  rcases h with ⟨e,a⟩|⟨q,hq,hx',hy,he⟩
  · refine ⟨p,hp,hd,?_,?_⟩
    · rw [← e]; exact hx
    rw [← e]
    exact p.mono _ _ _ _ a hl
  obtain ⟨r,hr,u,v⟩ := t.dir p hp q hq
  change Q.Ext p r at u
  change Q.Ext q r at v
  refine ⟨r,hr,u.d hd,v.s hy,?_⟩
  apply r.mono c _ 0 _ (Fin.zero_le _)
  apply (v.edges _ hx' _ hy he).2 _ (u.d hd) hc
  exact r.mono _ _ (lvl x) _ (by exact Fin.le_last _) ((u.old _ hd _ hx _).mpr hl)

def cut (p : Q) (c : C) (y : W) : Q where
  s := p.s
  d := insert c p.d
  l := fun d x i => if d = c then y ≤ pt x i else p.l d x i
  mono := by
    intro d x i j h
    split
    · exact fun a => a.trans (Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,h⟩))
    exact p.mono _ _ _ _ h

lemma cut_ext (p : Q) (c : C) (y : W) (hc : c ∉ p.d) : p ≤ cut p c y := by
  refine ⟨fun _ h => h,Finset.subset_insert _ _,?_,?_⟩
  · intro d hd x hx i
    simp [cut,show d ≠ c from fun e => hc (e ▸ hd)]
  intro x hx z hz he
  refine ⟨he.1,?_⟩
  intro d hd h
  by_cases e : d = c
  · simp only [cut,if_pos e]
    exact fun a => a.trans (Prod.Lex.toLex_le_toLex.mpr (.inl he.1))
  simp only [cut,if_neg e]
  exact he.2 d ((Finset.mem_insert.mp hd).resolve_left e) h

lemma bit_sep (a : X) (x y : W) (h : x < y) :
    ∀ᶠ t in F Q, ∃ n, ¬ bit (a,n) x t ∧ bit (a,n) y t := by
  let D := {p : Q | ∃ n : ℕ, (a,n) ∈ p.d ∧ blk x ∈ p.s ∧ blk y ∈ p.s ∧
    ¬p.l (a,n) (blk x) (lvl x) ∧ p.l (a,n) (blk y) (lvl y)}
  have hd : IsCofinal D := by
    intro p
    let q := (p.add (blk x)).add (blk y)
    obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (q.d.image Prod.snd)
    have hc : (a,n) ∉ q.d := fun he => hn (Finset.mem_image_of_mem _ he)
    refine ⟨cut q (a,n) y,⟨n,Finset.mem_insert_self _ _,?_,?_,?_,?_⟩,
      le_trans (le_trans (Q.adds _ _) (Q.adds _ _)) (cut_ext _ _ _ hc)⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_self _ _
    · simpa [cut,pt,blk,lvl] using h.not_ge
    simp [cut,pt,blk,lvl]
  filter_upwards [meet hd] with t ht
  obtain ⟨p,hp,n,hc,hx,hy,hn,hl⟩ := ht
  refine ⟨n,?_,p,hp,hc,hy,hl⟩
  rintro ⟨q,hq,hc',hx',he⟩
  obtain ⟨r,_,u,v⟩ := t.dir p hp q hq
  change Q.Ext p r at u
  change Q.Ext q r at v
  exact hn ((u.old _ hc _ hx _).mp ((v.old _ hc' _ hx' _).mpr he))

lemma goodCount {a : I → Pt P → Prop} [Countable I] (ha : ∀ i, Good (a i)) :
    Good (fun t => ∀ i, a i t) := by
  apply (faS ha).congr
  filter_upwards [allC fun i : I => see (P := P) i] with t ht
  simp [ht]

abbrev L := Lex (ℕ → Bool)
def seq (a : X) (x : W) (t : Pt Q) : L := toLex (fun n => decide (bit (a,n) x t))

lemma goodEq {a b : Pt P → Prop} (ha : Good a) (hb : Good b) :
    Good (fun t => decide (a t) = decide (b t)) :=
  ((ha.imp hb).and (hb.imp ha)).congr (Eventually.of_forall fun _ => by simp [iff_iff_implies_and_implies])

lemma goodOrder (a : X) (x y : W) : Good (fun t => seq a x t ≤ seq a y t) := by
  have H : Good (fun t => ∀ n : ℕ, (∀ j : ℕ, j < n → seq a y t j = seq a x t j) →
        ¬(¬ bit (a,n) y t ∧ bit (a,n) x t)) :=
    goodCount fun n => (goodCount fun j => (goodConst (j < n)).imp
      (goodEq (bitGood (a,j) y) (bitGood (a,j) x))).imp
        (((bitGood (a,n) y).neg.and (bitGood (a,n) x)).neg)
  apply H.congr
  refine Eventually.of_forall fun t => ?_
  rw [← not_lt]
  change _ ↔ ¬ ∃ n, (∀ j, j < n → seq a y t j = seq a x t j) ∧ seq a y t n < seq a x t n
  simp only [not_exists,not_and]
  apply forall_congr'
  intro n
  apply imp_congr_right
  intro _
  simp [seq,Bool.lt_iff]

lemma seqMono (a : X) {x y : W} {t : Pt Q} (hy : blk y ≤ a) (h : po x y t) :
    seq a x t ≤ seq a y t := by
  apply le_of_not_gt
  rintro ⟨n,_,hlt⟩
  have H : ¬ bit (a,n) y t ∧ bit (a,n) x t := by
    simpa [seq,Bool.lt_iff] using hlt
  exact H.1 (bit_mono h hy H.2)

lemma seqInj (a : X) : ∀ᶠ t in F Q, ∀ x, t.has x → ∀ y, t.has y →
    seq a x t = seq a y t → x = y := by
  have h : ∀ᶠ t in F Q, ∀ x, t.has x → ∀ y, t.has y → x < y → seq a x t ≠ seq a y t := by
    apply allS
    intro x
    apply allS
    intro y
    by_cases e : x < y
    · filter_upwards [bit_sep a x y e] with t ht _ he
      obtain ⟨n,hx,hy⟩ := ht
      have := congrFun (congrArg ofLex he) n
      simp [seq,hx,hy] at this
    exact Eventually.of_forall fun _ h => (e h).elim
  filter_upwards [h] with t ht x hx y hy he
  exact le_antisymm (le_of_not_gt fun e => ht y hy x hx e he.symm)
    (le_of_not_gt fun e => ht x hx y hy e he)

abbrev Cylinder := ℕ × Finset ℕ
def Fits (s : Cylinder) (x : L) := ∀ j, j < s.1 → (x j = true ↔ j ∈ s.2)

lemma fitsGood (s : Cylinder) (a : X) (x : W) :
    Good (fun t => Fits s (seq a x t)) := by
  unfold Fits
  apply goodCount
  intro j
  apply (goodConst _).imp
  apply (((bitGood (a,j) x).imp (goodConst (j ∈ s.2))).and
    ((goodConst (j ∈ s.2)).imp (bitGood (a,j) x))).congr
  exact Eventually.of_forall fun _ => by simp [seq,iff_iff_implies_and_implies]

def Agree (x y : L) (n : ℕ) := ∀ i, i < n → x i = y i

lemma around {A : Type} (f : A → L) (hf : Function.Injective f)
    {x : A} {lo hi : Option A}
    (h : InBasicOpen (fun x y => f x ≤ f y) lo hi x) :
    ∃ s, Fits s (f x) ∧ ∀ y, Fits s (f y) →
      InBasicOpen (fun x y => f x ≤ f y) lo hi y := by
  have l : ∃ n, ∀ y, Agree (f x) (f y) n → ∀ z ∈ lo, f z ≤ f y ∧ z ≠ y := by
    cases lo with
    | none => exact ⟨0,by simp⟩
    | some z =>
      have hz := h.1 z rfl
      obtain ⟨i,hi,he⟩ := lt_of_le_of_ne hz.1 (fun e => hz.2 (hf e))
      refine ⟨i+1,fun y hy u hu => ?_⟩
      cases hu
      have e : f z < f y := ⟨i,fun j hj =>
        (hi j hj).trans (hy j (Nat.lt_succ_of_lt hj)),he.trans_eq (hy i (lt_add_one _))⟩
      exact ⟨e.le,fun h => e.ne (congrArg f h)⟩
  have r : ∃ n, ∀ y, Agree (f x) (f y) n → ∀ z ∈ hi, f y ≤ f z ∧ y ≠ z := by
    cases hi with
    | none => exact ⟨0,by simp⟩
    | some z =>
      have hz := h.2 z rfl
      obtain ⟨i,hi,he⟩ := lt_of_le_of_ne hz.1 (fun e => hz.2 (hf e))
      refine ⟨i+1,fun y hy u hu => ?_⟩
      cases hu
      have e : f y < f z := ⟨i,fun j hj =>
        (hy j (Nat.lt_succ_of_lt hj)).symm.trans (hi j hj),
        (hy i (lt_add_one _)).symm.trans_lt he⟩
      exact ⟨e.le,fun h => e.ne (congrArg f h)⟩
  obtain ⟨n,hn⟩ := l
  obtain ⟨m,hm⟩ := r
  let s : Cylinder := (max n m,(Finset.range (max n m)).filter (fun i => f x i = true))
  have hx : Fits s (f x) := by intro i hi; simp [s,show i < max n m from hi]
  refine ⟨s,hx,fun y hy => ?_⟩
  have e : Agree (f x) (f y) (max n m) := by
    intro i hi
    exact Bool.eq_iff_iff.mpr ((hx i hi).trans (hy i hi).symm)
  exact ⟨hn y fun i hi => e i (hi.trans_le (le_max_left _ _)),
    hm y fun i hi => e i (hi.trans_le (le_max_right _ _))⟩

section OrderModel
variable {t : Pt Q} {a b r d w : M t} {s : Set W}
abbrev El (a : M t) := Members E a

structure View (a : M t) (s : Set W) where
  ix : El a → W
  hx : ∀ x, t.has (ix x)
  hs : ∀ x, ix x ∈ s
  eq : ∀ x, idx t (ix x) = up x.val

lemma view (ha : up a = seg t s) : Nonempty (View a s) := by
  have H : ∀ x : El a, ∃ i, t.has i ∧ i ∈ s ∧ idx t i = up x.val := by
    intro x
    have hx : up x.val ∈ up a := x.property
    rwa [ha,seg,mvs] at hx
  choose i hi hs he using H
  exact ⟨i,hi,hs,he⟩

lemma View.inj (v : View a s) : Function.Injective v.ix := by
  intro x y he
  apply Subtype.ext
  apply uinj
  rw [←v.eq,←v.eq,he]

lemma View.surj (v : View a s) (bt : Base t) (ha : up a = seg t s)
    (i : W) (hi : t.has i) (hs : i ∈ s) : ∃ x, v.ix x = i := by
  have h : idx t i ∈ up a := by rw [ha,seg,mvs]; exact ⟨i,hi,hs,rfl⟩
  obtain ⟨x,hx⟩ := down (bt.tr _ (uin a) _ h)
  let y : El a := ⟨x,by unfold E; rwa [hx]⟩
  exact ⟨y,idxInj (v.hx y) hi ((v.eq y).trans hx)⟩

def Coded (a r : M t) (R : W → W → Prop) :=
  ∀ x y : El a, ∀ i j : W, t.has i → t.has j →
    idx t i = up x.val → idx t j = up y.val → (OnMembers E a r x y ↔ R i j)

lemma codeOrder (s : Set W) (R : W → W → Pt Q → Prop) (h : ∀ i j, Good (R i j)) :
    ∀ᶠ t in F Q, ∀ a : M t, up a = seg t s →
      ∃ r : M t, RelationOn E r a a ∧ Coded a r (fun i j => R i j t) := by
  obtain ⟨f,hf,hg⟩ := graphRep (I := W) (J := W) (P := Q) ri ri
    (fun i j => (goodConst (i ∈ s ∧ j ∈ s)).and (h i j))
  filter_upwards [base,hf.ins,hg] with t bt hi he a ha
  obtain ⟨r,hr⟩ := down hi
  rw [← hr] at he
  refine ⟨r,bt.ron ?_,?_⟩
  · intro z hz
    obtain ⟨_,_,⟨i,j,hx,hy,⟨⟨hs,ht⟩,_⟩,rfl,rfl⟩,rfl⟩ := (he z).mp hz
    rw [ha,seg]
    exact ⟨_,mvs.mpr ⟨i,hx,hs,rfl⟩,_,mvs.mpr ⟨j,hy,ht,rfl⟩,rfl⟩
  intro x y i j hi hj ei ej
  unfold OnMembers
  rw [bt.rel,graph_iff he]
  constructor
  · rintro ⟨k,l,hk,hl,⟨_,hr'⟩,ek,el⟩
    rwa [idxInj hi hk (ei.trans ek.symm),idxInj hj hl (ej.trans el.symm)]
  intro hR
  obtain ⟨v⟩ := view ha
  have qi := idxInj hi (v.hx x) (ei.trans (v.eq x).symm)
  have qj := idxInj hj (v.hx y) (ej.trans (v.eq y).symm)
  exact ⟨i,j,hi,hj,⟨⟨qi.symm ▸ v.hs x,qj.symm ▸ v.hs y⟩,hR⟩,ei,ej⟩

lemma part (ha : up a = full t W) (h : Coded a r (fun i j => po i j t)) :
    IsPartialOrder (El a) (OnMembers E a r) := by
  obtain ⟨v⟩ := view (s := univ) ha
  have H := fun x y => h x y _ _ (v.hx x) (v.hx y) (v.eq x) (v.eq y)
  exact { refl := fun x => (H x x).mpr (.inl ⟨rfl,le_rfl⟩)
          trans := fun x y z e f => (H x z).mpr (po_trans ((H x y).mp e) ((H y z).mp f))
          antisymm := fun x y e f => v.inj
            (le_antisymm (po_le ((H x y).mp e)) (po_le ((H y x).mp f))) }

def Pick (s : Set W) (a : X) (c : Cylinder) (i : W) (t : Pt Q) :=
  First (fun j => t.has j ∧ j ∈ s ∧ Fits c (seq a j t)) i

lemma goodPick (s : Set W) (a : X) (c : Cylinder) (i : W) : Good (Pick s a c i) :=
  first_good (fun j => (goodConst (j ∈ s)).and (fitsGood c a j)) i

def DenseCode (s : Set W) (a : X) (i : W) (t : Pt Q) :=
  ∃ c, t.has c ∧ Pick s a c i t

lemma denseSet (s : Set W) (a : X) : ∀ᶠ t in F Q, ∀ w b : M t,
    up w = full t ℕ → up b = seg t s →
    ∃ d : M t, Injects E d w ∧ SubsetOf E d b ∧
      ∀ i, t.has i → DenseCode s a i t → idx t i ∈ up d := by
  obtain ⟨e⟩ : Nonempty (Cylinder ↪ ℕ) := show #Cylinder ≤ #ℕ by rw [mk_nat]; exact mk_le_aleph0
  have hd := rs (fun i => exS fun c => goodPick s a c i) ri
  let A := fun i c t => First (fun z => t.has z ∧ Pick s a z i t) c
  have hA : ∀ i c, Good (A i c) := fun i c => first_good (fun z => goodPick s a z i) c
  obtain ⟨f,hf,he⟩ := graphRep ri (fun c => ri (e c)) hA
  filter_upwards [base,hd.ins,hf.ins,he,allC (fun n : ℕ => see (P := Q) n)]
    with t bt hin hi hg hn w b hw hb
  obtain ⟨d,ed⟩ := down hin
  obtain ⟨g,eg⟩ := down hi
  rw [← eg] at hg
  have md : ∀ x, x ∈ up d ↔ ∃ i, t.has i ∧ DenseCode s a i t ∧ idx t i = x := by
    intro x
    rw [ed,mvs]
    rfl
  refine ⟨d,bt.inj (f := g) ?_ ?_ ?_ ?_,bt.sub.mpr ?_,fun i h k => (md _).mpr ⟨i,h,k,rfl⟩⟩
  · intro z hz
    obtain ⟨_,_,⟨i,c,hi,hc,ha,rfl,rfl⟩,rfl⟩ := (hg z).mp hz
    rw [hw]
    exact ⟨_,(md _).mpr ⟨_,hi,⟨c,hc,ha.1.2⟩,rfl⟩,_,mfull.mpr ⟨_,hn _,rfl⟩,rfl⟩
  · intro x hx
    obtain ⟨i,hi,hc,rfl⟩ := (md x).mp hx
    obtain ⟨c,hc'⟩ := first_ex (s := fun z => t.has z ∧ Pick s a z i t) hc
    rw [hw]
    exact ⟨_,mfull.mpr ⟨e c,hn _,rfl⟩,(graph_iff hg _ _).mpr ⟨_,_,hi,hc'.1.1,hc',rfl,rfl⟩⟩
  · intro x y z h k
    obtain ⟨i,c,hi,_,hc,rfl,rfl⟩ := (graph_iff hg _ _).mp h
    obtain ⟨j,d,hj,_,hd,hij,rfl⟩ := (graph_iff hg _ _).mp k
    obtain rfl := idxInj hj hi hij
    rw [first_eq hc hd]
  · intro x y z h k
    obtain ⟨i,c,_,_,hc,rfl,rfl⟩ := (graph_iff hg _ _).mp h
    obtain ⟨j,d,_,_,hd,rfl,he⟩ := (graph_iff hg _ _).mp k
    obtain rfl := e.injective (idxInj (hn _) (hn _) he)
    rw [first_eq hc.1.2 hd.1.2]
  intro x hx
  obtain ⟨i,hi,⟨c,_,hc⟩,rfl⟩ := (md _).mp hx
  rw [hb,seg,mvs]
  exact ⟨i,hi,hc.1.2.1,rfl⟩

lemma localExt (z : W) : ∀ᶠ t in F Q, ∀ w b a p : M t,
    up w = full t ℕ → up b = full t W → up a = idx t z →
    Coded b p (fun i j => po i j t) → HasSeparableExtension E w p a := by
  let s := Iio z
  let u := blk z
  filter_upwards [base,seqInj u,codeOrder s (fun x y t => seq u x t ≤ seq u y t) (goodOrder u),
    denseSet s u,allC fun c : Cylinder => see (P := Q) c] with t bt hin hc hd hh w b a p hw hb ha hp
  rw [idx_eq_seg] at ha
  obtain ⟨r,hr,he⟩ := hc a ha
  obtain ⟨d,hi,hs,hm⟩ := hd w a hw ha
  obtain ⟨v⟩ := view ha
  let f := fun x : El a => seq u (v.ix x) t
  have hf : Function.Injective f := fun x y e => v.inj (hin _ (v.hx x) _ (v.hx y) e)
  have H : OnMembers E a r = fun x y => f x ≤ f y :=
    funext fun x => funext fun y => propext (he x y _ _ (v.hx x) (v.hx y) (v.eq x) (v.eq y))
  refine ⟨r,d,hr,?_,?_,hi,hs,?_⟩
  · rw [H]
    exact { refl := fun _ => le_rfl
            trans := fun _ _ _ => le_trans
            antisymm := fun _ _ l r => hf (le_antisymm l r)
            total := fun _ _ => le_total _ _ }
  · intro x y h
    rw [H]
    have inc : ∀ x : El a, E x.val b := by
      intro q
      unfold E
      rw [hb,mfull]
      exact ⟨_,v.hx q,v.eq q⟩
    exact seqMono u (blk_le (v.hs y))
      ((hp ⟨x.val,inc x⟩ ⟨y.val,inc y⟩ _ _ (v.hx x) (v.hx y) (v.eq x) (v.eq y)).mp h)
  rw [H]
  rintro lo hi ⟨x,hx⟩
  obtain ⟨c,hc,hu⟩ := around f hf hx
  obtain ⟨i,hi⟩ := first_ex (s := fun j => t.has j ∧ j ∈ s ∧ Fits c (seq u j t))
    ⟨_,v.hx x,v.hs x,hc⟩
  obtain ⟨y,hy⟩ := v.surj bt ha i hi.1.1 hi.1.2.1
  refine ⟨y,?_,hu y ?_⟩
  · unfold E
    rw [← v.eq,hy]
    exact hm i hi.1.1 ⟨c,hh _,hi⟩
  unfold f
  rw [hy]
  exact hi.1.2.2

def Window (i : X) (r d f : V) (n : ℕ) (t : Pt Q) :=
  ∃ z, In t z ∧ (z ∈ d ∧ ZFSet.pair z (idx t n) ∈ f) ∧
    (ZFSet.pair (idx t (pt i 0)) z ∈ r ∧ idx t (pt i 0) ≠ z) ∧
    (ZFSet.pair z (idx t (pt i 2)) ∈ r ∧ z ≠ idx t (pt i 2))

lemma windowGood (i : X) (r d f : Pt Q → V) (n : ℕ) (hr : Rep r) (hd : Rep d) (hf : Rep f) :
    Good (fun t => Window i (r t) (d t) (f t) n t) := by
  unfold Window
  apply exV
  intro z
  exact (((rv z).mem hd).and (((rv z).op (ri n)).mem hf)).and
    (((((ri (pt i 0)).op (rv z)).mem hr).and ((ri (pt i 0)).eq (rv z)).neg).and
    ((((rv z).op (ri (pt i 2))).mem hr).and ((rv z).eq (ri (pt i 2))).neg))

lemma globalFail : ∀ᶠ t in F Q, ∀ w b p : M t,
    up w = full t ℕ → up b = full t W → Coded b p (fun i j => po i j t) →
    ¬ HasSeparableExtension E w p b := by
  have H : ∀ᶠ t in F Q, ∀ r, In t r → ∀ d, In t d → ∀ f, In t f →
      (∀ i, t.has i → ∃ n, t.has n ∧ Window i r d f n t) →
      ∃ i, t.has i ∧ ∃ k, t.has k ∧ ∃ n, t.has n ∧
        ((i ≠ k ∧ edge i k t) ∧ Window i r d f n t ∧ Window k r d f n t) := by
    apply allV
    intro r
    apply allV
    intro d
    apply allV
    intro f
    exact collision clash (fun _ _ => hitG _) (fun i n => windowGood i _ _ _ n (rv r) (rv d) (rv f))
  filter_upwards [base,H,allS fun i : X => allC fun j : T => see (P := Q) (pt i j)]
    with t bt hc hv w b p hw hb hp
  rintro ⟨r,d,_,hl,he,⟨f,⟨_,hf⟩,hi⟩,hs,hd⟩
  have hex : ∀ i : X, t.has i → ∀ j, ∃ y : El b, up y.val = idx t (pt i j) := by
    intro i h j
    have Hm : idx t (pt i j) ∈ up b := by rw [hb,mfull]; exact ⟨_,hv i h j,rfl⟩
    obtain ⟨x,hx⟩ := down (bt.tr _ (uin b) _ Hm)
    exact ⟨⟨x,by unfold E; rwa [hx]⟩,hx⟩
  choose v ev using hex
  have rel : ∀ i h j k, j ≤ k → OnMembers E b r (v i h j) (v i h k) := by
    intro i h j k hj
    exact he _ _ ((hp _ _ _ _ (hv i h j) (hv i h k) (ev i h j).symm
      (ev i h k).symm).mpr (.inl ⟨rfl,hj⟩))
  have ne : ∀ i h j k, j ≠ k → v i h j ≠ v i h k := by
    intro i h j k hj e
    have eq := idxInj (hv i h j) (hv i h k)
      ((ev i h j).symm.trans ((congrArg (fun y : El b => up y.val) e).trans (ev i h k)))
    exact hj (congrArg lvl eq)
  have total : ∀ i, t.has i → ∃ n, t.has n ∧ Window i (up r) (up d) (up f) n t := by
    intro i h
    obtain ⟨x,hx,hlo,hhi⟩ := hd (some (v i h 0)) (some (v i h 2))
      ⟨v i h 1,by
        constructor
        · intro y hy
          cases hy
          exact ⟨rel i h 0 1 (by decide),ne i h 0 1 (by decide)⟩
        intro y hy
        cases hy
        exact ⟨rel i h 1 2 (by decide),ne i h 1 2 (by decide)⟩⟩
    obtain ⟨z,⟨hz,hr⟩,_⟩ := hf x.val hx
    unfold E at hz
    rw [hw,mfull] at hz
    obtain ⟨n,hn,ez⟩ := hz
    have l := hlo _ rfl
    have u := hhi _ rfl
    refine ⟨n,hn,_,uin x.val,⟨hx,by rw [ez]; exact bt.rel.mp hr⟩,?_,?_⟩
    · rw [← ev i h 0]
      exact ⟨bt.rel.mp l.1,fun e => l.2 (Subtype.ext (uinj e))⟩
    rw [← ev i h 2]
    exact ⟨bt.rel.mp u.1,fun e => u.2 (Subtype.ext (uinj e))⟩
  obtain ⟨i,h,k,g,n,hn,⟨_,hed⟩,⟨z,hz,⟨hz',hzf⟩,_,hzu,hnz⟩,
    ⟨y,hy,⟨hy',hyf⟩,⟨hyl,_⟩,_⟩⟩ := hc _ (uin r) _ (uin d) _ (uin f) total
  obtain ⟨x,rfl⟩ := down hz
  obtain ⟨x',rfl⟩ := down hy
  obtain ⟨m,em⟩ := down (bt.tr _ (uin w) (idx t n) (by rw [hw,mfull]; exact ⟨n,hn,rfl⟩))
  rw [← em] at hzf hyf
  obtain rfl := hi x x' m (bt.rel.mpr hzf) (bt.rel.mpr hyf)
  let u : El b := ⟨x,hs x hz'⟩
  rw [← ev i h 2] at hzu hnz
  rw [← ev k g 0] at hyl
  have h1 : OnMembers E b r u (v i h 2) := bt.rel.mpr hzu
  have h2 : OnMembers E b r (v k g 0) u := bt.rel.mpr hyl
  have h3 := he (v i h 2) (v k g 0)
    ((hp _ _ _ _ (hv i h 2) (hv k g 0) (ev i h 2).symm (ev k g 0).symm).mpr (.inr hed))
  have eq := hl.antisymm _ _ h1 (hl.trans _ _ _ h3 h2)
  exact hnz (congrArg (fun x : El b => up x.val) eq)

end OrderModel

lemma Xne : Nonempty X := Cardinal.nonempty_ord_toType
  (ne_of_gt (zero_le.trans_lt (lt_succ _)))

lemma realFailure : ∀ᶠ t in F Q, ∀ w a r : M t, up w = full t ℕ → up a = full t Y →
    PowerSetOf E r w → ¬ Injects E r a := by
  obtain ⟨b⟩ := Xne
  let f := fun (i : X) (t : Pt Q) => vs t (fun n => bit (b,n) (pt i 0) t) (idx t)
  have hf : ∀ i, Rep (f i) := fun i => rs (fun n => bitGood (b,n) (pt i 0)) ri
  have hin : ∀ᶠ t in F Q, ∀ i k, t.has i → t.has k → f i t = f k t → i = k := by
    filter_upwards [seqInj b,allS fun i => see (P := Q) (pt i 0),allC fun n : ℕ => see n]
      with t hs hu hn i k hi hk eq
    have hb : ∀ i n, idx t n ∈ f i t ↔ bit (b,n) (pt i 0) t := by
      intro x n
      rw [show f x t = _ from rfl,mvs]
      constructor
      · rintro ⟨m,hm,h,e⟩
        rwa [← idxInj hm (hn n) e]
      exact fun h => ⟨n,hn n,h,rfl⟩
    apply congrArg blk
      (a₁ := pt i 0) (a₂ := pt k 0)
    apply hs _ (hu _ hi) _ (hu _ hk)
    apply ofLex.injective
    funext n
    simp only [seq,ofLex_toLex,← hb,eq]
  have cc := ccc X Y (by rw [ySize]; exact le_succ _) (by rw [xSize,ySize]; exact lt_succ _)
  filter_upwards [base,noninj cc f hf hin,allS fun i => (hf i).ins] with t bt ht hu w a r hw ha hr
  apply ht _ _ _ ha
  intro i hi
  obtain ⟨x,hx⟩ := down (hu i hi)
  rw [← hx]
  apply (hr x).mpr
  apply bt.sub.mpr
  rw [hw,hx]
  intro z hz
  obtain ⟨n,hn,_,rfl⟩ := mvs.mp hz
  exact mfull.mpr ⟨n,hn,rfl⟩

lemma wLarge : #Y < #W := by
  have hin : Function.Injective (fun i => pt i 0) := fun _ _ h => congrArg blk h
  exact lt_of_lt_of_le (show #Y < #X by rw [ySize,xSize]; exact lt_succ _) (mk_le_of_injective hin)

def emp : Q := ⟨∅,∅,fun _ _ _ => False,fun _ _ _ _ _ => id⟩

theorem result : type_of% @OMA.S_mo_271154.main := by
  have c₁ := ccc Y ℕ (by rw [mk_nat]) (by rw [mk_nat,ySize]; exact lt_succ _)
  have c₂ := ccc W Y (by rw [ySize]; exact le_succ _) wLarge
  obtain ⟨t,_,hz,⟨w,hw,hw'⟩,hy,hx,h₁,h₂,hr,hc,hl,hg⟩ := possible emp
    ((zfc (P := Q)).and (omega_model.and ((rfull Y).ins.and ((rfull W).ins.and
    ((nextCard c₁ ybound).and ((nextCard c₂ wbound).and (realFailure.and
    ((codeOrder univ po poGood).and ((allS localExt).and globalFail)))))))))
  have H := hz w hw'
  obtain ⟨y,ey⟩ := down hy
  obtain ⟨x,ex⟩ := down hx
  obtain ⟨r,hp⟩ := H.powerSet w
  obtain ⟨p,hpo,he⟩ := hc x ex
  refine ⟨M t,E,H,w,y,x,r,p,hw',h₁ w y hw ey,h₂ y x ey ex,hp,
    hr w y r hw ey hp,hpo,part ex he,?_,hg w x p hw ex he⟩
  intro a ha
  unfold E at ha
  rw [ex,mfull] at ha
  obtain ⟨i,hi,ei⟩ := ha
  exact hl i hi w x a p hw ex ei.symm he

end Gen271154

theorem OMA.solution : type_of% @OMA.S_mo_271154.main := Gen271154.result

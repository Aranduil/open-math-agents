import OMAStatements.S_mo_509800
import Mathlib

/-!
# A finite subgroup criterion for Arikan's question

Source: Ahmet Arikan, https://mathoverflow.net/questions/509800 (CC BY-SA).
Credit: @kumagi

A vertex records finite subgroups B < K. An edge retains the trace of B
and moves each member of K into the new B by internal conjugation.
We rank edges avoiding a given element. The test can be restricted to
edges satisfying the cardinal bounds of edge_growth. These follow by
induction on a finite p-group, passing to its central quotient.

H2 and H3 are proved here. H1 is sufficient by compactness and the rank
obstruction. It is also necessary, even with singleton menus. No
solubility or FC condition on proper subgroups is needed. Construction
of the ranked diagrams is still open.
-/

namespace OMA.R_mo_509800_R2
open OMA.S_mo_509800
open scoped Classical
noncomputable section

/-- Fixed finite menus and well-founded comparison relations. For each
finite horizon one may choose a different diagram. All subgroup tests on a
chosen vertex take place inside its finite first component. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (G : Type) (_ : Group G),
    let V := Subgroup G × Subgroup G
    let edge (v w : V) :=
      v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
      ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
    ∃ (F : ℕ → Finset V) (R : G → V → V → Prop), (∀ z, WellFounded (R z)) ∧
    let valid (a : V) :=
      Finite a.1 ∧ IsPGroup p a.1 ∧
      ∀ z ∈ a.1, ∀ v w : V, w.1 ≤ a.1 → z ∉ w.1 →
        Nat.card v.1 ∣ Nat.card w.2 → p * Nat.card v.1 ≤ Nat.card w.1 → edge v w → R z w v
    ∀ n : ℕ, ∃ f : ℕ → V, (∀ i ≤ n, f i ∈ F i ∧ valid (f i)) ∧
      ∀ i < n, edge (f i) (f (i+1))

/-- Compactness for heterogeneous finite menus. -/
def H2 : Prop :=
  ∀ (V : Type) (F : ℕ → Finset V) (P : V → Prop) (E : V → V → Prop),
    (∀ n : ℕ, ∃ f : ℕ → V, (∀ i ≤ n, f i ∈ F i ∧ P (f i)) ∧
      ∀ i < n, E (f i) (f (i+1))) →
    ∃ f : ℕ → V, ∀ i, f i ∈ F i ∧ P (f i) ∧ E (f i) (f (i+1))

/-- Perfection is automatic, without assumptions on orders of elements. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G], ¬ InvariablyGenerated G →
    (∀ H : Subgroup G, H ≠ ⊤ → InvariablyGenerated H) → Group.IsPerfect G

open Filter in
theorem compact_menus : H2 := by
  intro V F P E h
  choose a ha he using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have large (i : ℕ) : ∀ᶠ n in (u : Filter ℕ), i ≤ n :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  have pick (i : ℕ) : ∃ v ∈ F i, ∀ᶠ n in (u : Filter ℕ), a n i = v := by
    have t : ∃ᶠ n in (u : Filter ℕ), ∃ v ∈ F i, a n i = v :=
      ((large i).mono fun n m => ⟨_,(ha n i m).1,rfl⟩).frequently
    obtain ⟨v,m,d⟩ := (frequently_exists_finset (F i)).mp t
    exact ⟨v,m,Ultrafilter.frequently_iff_eventually.mp d⟩
  choose f hf hu using pick
  refine ⟨f,fun i => ⟨hf i,?_⟩⟩
  obtain ⟨n,h,nm,nn⟩ := ((large (i+1)).and ((hu i).and (hu (i+1)))).exists
  rw [← nm,← nn]
  exact ⟨(ha n i (by omega)).2,he n i h⟩

open scoped commutatorElement in
theorem automatic_perfection : H3 := by
  intro G inst bad good
  unfold InvariablyGenerated at bad
  push Not at bad
  obtain ⟨D,hd,cover⟩ := bad
  let N := commutator G
  have decomp (g : G) : ∃ n ∈ N, ∃ h ∈ D, g = n*h := by
    obtain ⟨k,hk⟩ := cover g
    have m : ⁅g,k⁻¹⁆ ∈ N :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact ⟨_,m,_,hk,by rw [commutatorElement_def]; group⟩
  constructor
  change N = ⊤
  by_contra ne
  have all : D.subgroupOf N = ⊤ := by
    by_contra lt
    obtain ⟨x,hx⟩ := good N ne _ lt
    obtain ⟨g,hg⟩ := cover x
    obtain ⟨n,hn,d,dd,rfl⟩ := decomp g
    apply hx ⟨n,hn⟩
    change n⁻¹ * (x : G) * n ∈ D
    convert D.mul_mem (D.mul_mem dd hg) (D.inv_mem dd) using 1
    group
  apply hd
  apply top_unique
  intro x _
  obtain ⟨n,hn,d,dd,rfl⟩ := decomp x
  exact D.mul_mem (show (⟨n,hn⟩ : N) ∈ D.subgroupOf N by rw [all]; trivial) dd

variable {G : Type} [Group G]

private lemma missing {K L : Subgroup G} (h : L < K) : ∃ x ∈ K, x ∉ L := by
  by_contra! t
  exact h.not_ge (fun _ m => t _ m)

private lemma nonIG_of_cover {K D : Subgroup G} (h : D < K)
    (c : ∀ x ∈ K, ∃ g ∈ K, g⁻¹ * x * g ∈ D) : ¬ InvariablyGenerated K := by
  intro ig
  obtain ⟨x,hx⟩ := ig (D.subgroupOf K) (mt Subgroup.subgroupOf_eq_top.mp h.not_ge)
  obtain ⟨g,hg,m⟩ := c x x.property
  exact hx ⟨g,hg⟩ m

private lemma push_cover {L : Type} [Group L] (f : L →* G) (inj : Function.Injective f)
    (bad : ¬ InvariablyGenerated L) :
    ∃ D : Subgroup G, D < f.range ∧ ∀ x ∈ f.range, ∃ g ∈ f.range, g⁻¹ * x * g ∈ D := by
  unfold InvariablyGenerated at bad
  push Not at bad
  obtain ⟨D,hd,c⟩ := bad
  refine ⟨D.map f,?_,?_⟩
  · refine lt_of_le_of_ne (by rw [MonoidHom.range_eq_map]; exact Subgroup.map_mono le_top) ?_
    intro e
    apply hd
    apply top_unique
    intro x _
    obtain ⟨y,hy,t⟩ := Subgroup.mem_map.mp
      (show f x ∈ D.map f by rw [e]; exact ⟨x,rfl⟩)
    exact inj t ▸ hy
  · rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg⟩ := c x
    exact ⟨f g,⟨g,rfl⟩,by simpa using Subgroup.mem_map_of_mem f hg⟩

/-- The two unions along a path give an internal conjugacy cover.
The trace identity prevents the second union from catching up. -/
theorem path_cover (f : ℕ → Subgroup G × Subgroup G) :
  let edge (v w : Subgroup G × Subgroup G) :=
    v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
    ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
  (∀ i, edge (f i) (f (i+1))) →
  let K := ⨆ i, (f i).1
  let D := ⨆ i, (f i).2
  Monotone (fun i => (f i).1) ∧ D < K ∧ ∀ x ∈ K, ∃ g ∈ K, g⁻¹ * x * g ∈ D := by
  intro edge h K D
  have l : Monotone (fun i => (f i).1) :=
    monotone_nat_of_le_succ fun i => (h i).2.2.1
  have r : Monotone (fun i => (f i).2) := by
    refine monotone_nat_of_le_succ fun i => ?_
    exact (h i).2.2.2.1.le.trans inf_le_right
  have sub (i : ℕ) : (f i).1 ≤ K := le_iSup (fun j => (f j).1) i
  have sub' (i : ℕ) : (f i).2 ≤ D := le_iSup (fun j => (f j).2) i
  refine ⟨l,lt_of_le_of_ne (iSup_le fun i => (h i).1.le.trans (sub i)) ?_,?_⟩
  · obtain ⟨x,hx,out⟩ := missing (h 0).1
    have avoid (n : ℕ) : x ∉ (f n).2 := by
      induction n with
      | zero => exact out
      | succ n ih =>
        intro m
        apply ih
        rw [(h n).2.2.2.1]
        exact ⟨l (Nat.zero_le n) hx,m⟩
    intro eq
    obtain ⟨i,m⟩ := (Subgroup.mem_iSup_of_directed r.directed_le).mp
      (show x ∈ D from eq.symm ▸ sub 0 hx)
    exact avoid i m
  · intro x m
    obtain ⟨i,u⟩ := (Subgroup.mem_iSup_of_directed l.directed_le).mp m
    obtain ⟨g,b,c⟩ := (h i).2.2.2.2 x u
    exact ⟨g,sub _ b,sub' _ c⟩

private lemma contains_finite {L : ℕ → Subgroup G} (h : Monotone L)
    {S : Set G} (fin : S.Finite) (sub : S ⊆ (↑(⨆ i, L i) : Set G)) :
    ∃ n, S ⊆ (L n : Set G) := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert a S _ _ ih =>
    obtain ⟨i,m⟩ := (Subgroup.mem_iSup_of_directed h.directed_le).mp (sub (Set.mem_insert a S))
    obtain ⟨j,d⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) sub)
    exact ⟨max i j,Set.insert_subset (h (le_max_left _ _) m)
      (fun _ t => h (le_max_right _ _) (d t))⟩

private lemma local_union {L : ℕ → Subgroup G} (h : Monotone L)
    (fin : ∀ i, Finite (L i)) :
    let U := ⨆ i, L i
    ∀ K : Subgroup U, K.FG → Finite K := by
  intro U K fg
  obtain ⟨s,e,t⟩ := (Subgroup.fg_iff K).mp fg
  obtain ⟨n,sub⟩ := contains_finite h (t.image U.subtype) (by
    rintro _ ⟨x,_,rfl⟩;exact x.property)
  have b : K ≤ (L n).comap U.subtype := by
    rw [← e,Subgroup.closure_le]
    exact fun x hx => sub ⟨x,hx,rfl⟩
  let f (a : K) : L n := ⟨a.val.val,b a.property⟩
  exact Finite.of_injective f (fun a b m => Subtype.ext (Subtype.ext (congrArg (fun a : L n => (a : G)) m)))

/-- Every finite part of an internal cover can be extended using only
one new conjugator per element of the old finite subgroup. -/
theorem extend_trace {K D : Subgroup G}
    (lf : ∀ s : Set G, s.Finite → s ⊆ K → Finite (Subgroup.closure s))
    (c : ∀ x ∈ K, ∃ g ∈ K, g⁻¹ * x * g ∈ D)
    {x : G} (out : x ∉ D) {A : Subgroup G} (a : A ≤ K) (fin : Finite A) (xa : x ∈ A) :
  let edge (v w : Subgroup G × Subgroup G) :=
    v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
    ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
  ∃ B : Subgroup G, B ≤ K ∧ Finite B ∧ x ∈ B ∧ edge (A,A ⊓ D) (B,B ⊓ D) := by
  intro edge
  choose g hg hg' using fun i : A => c i (a i.property)
  let S := (A : Set G) ∪ Set.range g
  have sf : S.Finite := (Set.toFinite _).union (Set.finite_range _)
  have sk : S ⊆ K := by
    rintro y (m|⟨i,rfl⟩)
    · exact a m
    · exact hg i
  let B := Subgroup.closure S
  have sub : A ≤ B := fun _ m => Subgroup.subset_closure (Or.inl m)
  have b (i : A) : g i ∈ B := Subgroup.subset_closure (Or.inr ⟨i,rfl⟩)
  refine ⟨B,(Subgroup.closure_le K).mpr sk,lf S sf sk,sub xa,?_,?_,sub,?_,?_⟩
  · exact lt_of_le_not_ge inf_le_left fun h => out (h xa).2
  · exact lt_of_le_not_ge inf_le_left fun h => out (h (sub xa)).2
  · change A ⊓ D = A ⊓ (B ⊓ D)
    rw [← inf_assoc,inf_eq_left.mpr sub]
  · intro y hy
    let i : A := ⟨y,hy⟩
    exact ⟨g i,b i,B.mul_mem (B.mul_mem (B.inv_mem (b i)) (sub hy)) (b i),hg' i⟩

private lemma start_trace {K : Subgroup G}
    (lf : ∀ s : Set G, s.Finite → s ⊆ K → Finite (Subgroup.closure s))
    {x : G} (hx : x ∈ K) :
    ∃ A : Subgroup G, A ≤ K ∧ Finite A ∧ x ∈ A := by
  have t : ({x} : Set G) ⊆ K := Set.singleton_subset_iff.mpr hx
  exact ⟨_,(Subgroup.closure_le K).mpr t,lf _ (Set.finite_singleton x) t,
    Subgroup.subset_closure (Set.mem_singleton _)⟩

/-- A rank obstruction to a conjugacy cover in any subgroup omitting z. -/
theorem rank_obstruction {K D : Subgroup G}
    (lf : ∀ s : Set G, s.Finite → s ⊆ K → Finite (Subgroup.closure s))
    (h : D < K) (c : ∀ x ∈ K, ∃ g ∈ K, g⁻¹ * x * g ∈ D)
    (R : (Subgroup G × Subgroup G) → (Subgroup G × Subgroup G) → Prop)
    (wf : WellFounded R) :
  let edge (v w : Subgroup G × Subgroup G) :=
    v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
    ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
  (∀ v w : Subgroup G × Subgroup G, w.1 ≤ K → Finite w.1 → edge v w → R w v) → False := by
  intro edge desc
  obtain ⟨x,hx,out⟩ := missing h
  let T : Set (Subgroup G × Subgroup G) :=
    {v | v.1 ≤ K ∧ Finite v.1 ∧ x ∈ v.1 ∧ v.2 = v.1 ⊓ D}
  obtain ⟨A,a,fa,xa⟩ := start_trace lf hx
  obtain ⟨⟨M,L⟩,⟨b,fb,xb,e⟩,mn⟩ := wf.has_min T ⟨(A,A ⊓ D),a,fa,xa,rfl⟩
  change L = M ⊓ D at e
  subst L
  obtain ⟨B,d,fd,xd,r⟩ := extend_trace lf c out b fb xb
  exact mn (B,B ⊓ D) ⟨d,fd,xd,rfl⟩ (desc _ _ d fd r)

private lemma finite_sub {K L : Subgroup G} (h : K ≤ L) (fin : Finite L) : Finite K :=
  Finite.of_injective _ (Subgroup.inclusion_injective h)

/-- Cardinal decomposition of a subgroup along the central quotient. -/
private lemma split_card (A : Subgroup G) :
    Nat.card A = Nat.card ↥(A ⊓ Subgroup.center G) *
      Nat.card (A.map (QuotientGroup.mk' (Subgroup.center G))) := by
  let Z := Subgroup.center G
  let q := QuotientGroup.mk' Z
  let f := q.comp A.subtype
  have e : f.ker = (A ⊓ Z).subgroupOf A := by
    ext x
    rw [MonoidHom.mem_ker]
    change ((x.val : G) : G ⧸ Z) = 1 ↔ x.val ∈ A ∧ x.val ∈ Z
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun h => ⟨x.property,h⟩,And.right⟩
  have c := f.ker.card_mul_index
  rw [Subgroup.index_ker,e] at c
  have r : f.range = A.map q := by rw [show f = q.comp A.subtype from rfl,
    MonoidHom.range_comp,Subgroup.range_subtype]
  rw [r,Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (show A ⊓ Z ≤ A from inf_le_left)).toEquiv] at c
  exact c.symm

/-- Inside a finite p-group, if every element of A is conjugate into B,
the order of A divides that of B, even when A is not contained in B. -/
theorem cover_dvd {p : ℕ} (hp : p.Prime)
    (n : ℕ) (P : Type) [Group P] [Finite P] (sz : Nat.card P = n)
    (pg : IsPGroup p P) (A B : Subgroup P)
    (c : ∀ x ∈ A, ∃ g : P, g⁻¹ * x * g ∈ B) : Nat.card A ∣ Nat.card B := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    rcases subsingleton_or_nontrivial P with ss|nt
    · exact Subgroup.card_dvd_of_le (show A ≤ B from
        fun x _ => by rw [ss.elim x 1]; exact B.one_mem)
    let Z := Subgroup.center P
    let q := QuotientGroup.mk' Z
    have small : Nat.card (P ⧸ Z) < n := by
      have a : 1 < Nat.card Z := by
        let : Nontrivial Z := pg.center_nontrivial
        exact Finite.one_lt_card
      rw [← sz,Subgroup.card_eq_card_quotient_mul_card_subgroup Z]
      exact lt_mul_of_one_lt_right Nat.card_pos a
    have cent : A ⊓ Z ≤ B ⊓ Z := by
      intro x hx
      obtain ⟨g,t⟩ := c x hx.1
      rw [Subgroup.mem_center_iff.mp hx.2, mul_assoc, inv_mul_cancel, mul_one] at t
      exact ⟨t,hx.2⟩
    have proj : Nat.card (A.map q) ∣ Nat.card (B.map q) := by
      apply ih _ small (P ⧸ Z) rfl (pg.to_quotient Z)
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨g,t⟩ := c x hx
      exact ⟨q g,by simpa using Subgroup.mem_map_of_mem q t⟩
    rw [split_card A,split_card B]
    exact mul_dvd_mul (Subgroup.card_dvd_of_le cent) proj

/-- Trace-preserving edges have a multiplicative cost of at least p. -/
theorem edge_growth {p : ℕ} (hp : p.Prime)
    (v w : Subgroup G × Subgroup G) (fin : Finite w.1) (pg : IsPGroup p w.1) :
  let edge (v w : Subgroup G × Subgroup G) :=
    v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
    ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
  edge v w → Nat.card v.1 ∣ Nat.card w.2 ∧ p * Nat.card v.1 ≤ Nat.card w.1 := by
  intro edge e
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have l := e.2.2.1
  have r := e.2.1.le
  have d : Nat.card v.1 ∣ Nat.card w.2 := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe l).toEquiv,
        ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe r).toEquiv]
    apply cover_dvd hp _ w.1 rfl pg
    intro x hx
    obtain ⟨g,m,t⟩ := e.2.2.2.2 x.val hx
    exact ⟨⟨g,m⟩,t⟩
  have : Finite w.2 := finite_sub r fin
  have lt : Nat.card w.2 < Nat.card w.1 :=
    lt_of_not_ge fun u => e.2.1.ne (Subgroup.eq_of_le_of_card_ge r u)
  obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp pg
  obtain ⟨b,hb⟩ := IsPGroup.iff_card.mp
    (pg.of_injective _ (Subgroup.inclusion_injective r))
  rw [ha,hb] at lt
  have ba : b < a := lt_of_not_ge fun t => lt.not_ge (Nat.pow_le_pow_right hp.one_lt.le t)
  refine ⟨d,(Nat.mul_le_mul_left p (Nat.le_of_dvd Nat.card_pos d)).trans ?_⟩
  rw [hb,ha,← pow_succ']
  exact Nat.pow_le_pow_right hp.one_lt.le ba

/-- In particular, a path through n edges needs at least p^n times
as many elements as the first stage. -/
theorem path_growth {p : ℕ} (hp : p.Prime) (f : ℕ → Subgroup G × Subgroup G)
    (fin : ∀ i, Finite (f i).1) (pg : ∀ i, IsPGroup p (f i).1) :
  let edge (v w : Subgroup G × Subgroup G) :=
    v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
    ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
  (∀ i, edge (f i) (f (i+1))) →
  ∀ n : ℕ, p^n * Nat.card (f 0).1 ≤ Nat.card (f n).1 := by
  intro edge e n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (edge_growth hp _ _ (fin _) (pg _) (e n)).2

set_option maxHeartbeats 1300000 in
theorem realization (h1 : H1) (h2 : H2) (h3 : H3) :
    type_of% @OMA.S_mo_509800.main := by
  intro p hp
  obtain ⟨G,inst,F,R,wf,long⟩ := h1 p hp
  let V := Subgroup G × Subgroup G
  let edge (v w : V) :=
    v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
    ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
  let valid (a : V) :=
    Finite a.1 ∧ IsPGroup p a.1 ∧
    ∀ z ∈ a.1, ∀ v w : V, w.1 ≤ a.1 → z ∉ w.1 →
        Nat.card v.1 ∣ Nat.card w.2 → p * Nat.card v.1 ≤ Nat.card w.1 → edge v w → R z w v
  obtain ⟨f,h⟩ := h2 V F valid edge long
  let L (i : ℕ) := (f i).1
  let U := ⨆ i, L i
  obtain ⟨mon,small,c⟩ := path_cover f (fun i => (h i).2.2)
  have m : Monotone L := mon
  have fin (i : ℕ) : Finite (L i) := (h i).2.1.1
  have bad : ¬ InvariablyGenerated U := nonIG_of_cover small c
  have good : ∀ H : Subgroup U, H ≠ ⊤ → InvariablyGenerated H := by
    intro H lt
    by_contra wrong
    let j : H →* G := U.subtype.comp H.subtype
    have inj : Function.Injective j := U.subtype_injective.comp H.subtype_injective
    obtain ⟨D,d,cover⟩ := push_cover j inj wrong
    have ju : j.range ≤ U := by
      rintro _ ⟨x,rfl⟩
      exact x.val.property
    obtain ⟨z,_,out⟩ := missing (lt_top_iff_ne_top.mpr lt)
    have avoid : z.val ∉ j.range := by
      rintro ⟨x,hx⟩
      have e : x.val = z := Subtype.ext hx
      exact out (e ▸ x.property)
    have lf (s : Set G) (t : s.Finite) (l : s ⊆ j.range) :
        Finite (Subgroup.closure s) := by
      obtain ⟨n,sub⟩ := contains_finite m t (fun _ a => ju (l a))
      exact finite_sub ((Subgroup.closure_le _).mpr sub) (fin n)
    refine rank_obstruction lf d cover (R z.val) (wf z.val) ?_
    intro v w k fw e
    have t : ((w.1 : Set G) ∪ {z.val}).Finite :=
      (Set.toFinite _).union (Set.finite_singleton _)
    obtain ⟨i,b⟩ := contains_finite m t (by
      rintro y (l|l)
      · exact ju (k l)
      · rw [Set.mem_singleton_iff] at l
        exact l.symm ▸ z.property)
    have inc : w.1 ≤ L i := fun _ a => b (Or.inl a)
    have pw : IsPGroup p w.1 :=
      (show IsPGroup p (L i) from (h i).2.1.2.1).of_injective _
        (Subgroup.inclusion_injective inc)
    obtain ⟨div,sz⟩ := edge_growth hp v w fw pw e
    exact (h i).2.1.2.2 z.val (b (Or.inr rfl)) v w inc
      (fun a => avoid (k a)) div sz e
  refine ⟨U,inferInstance,local_union m fin,h3 U bad good,?_,bad,good⟩
  intro x
  obtain ⟨i,t⟩ := (Subgroup.mem_iSup_of_directed m.directed_le).mp x.property
  obtain ⟨k,hk⟩ := (h i).2.1.2.1 (⟨x.val,t⟩ : L i)
  refine ⟨k,Subtype.ext ?_⟩
  simpa using congrArg (L i).subtype hk

/-- Conversely, in a minimal non-IG group the graph avoiding each fixed
element is well founded. This uses no solubility or order hypothesis. -/
theorem deletion_wf (ig : ∀ H : Subgroup G, H ≠ ⊤ → InvariablyGenerated H) (z : G) :
  let edge (v w : Subgroup G × Subgroup G) :=
    v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
    ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
  WellFounded (fun w v => Finite w.1 ∧ z ∉ w.1 ∧ edge v w) := by
  intro edge
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,hf⟩
  obtain ⟨mon,lt,c⟩ := path_cover f (fun i => (hf i).2.2)
  apply nonIG_of_cover lt c (ig _ ?_)
  intro e
  have t : z ∈ ⨆ i, (f i).1 := by rw [e]; trivial
  obtain ⟨i,m⟩ := (Subgroup.mem_iSup_of_directed mon.directed_le).mp t
  exact (hf i).2.1 (mon (Nat.le_succ i) m)

/-- Any failure of IG in a locally finite group gives a path, starting
with any chosen element outside the covering subgroup. -/
theorem path_of_failure (lf : ∀ H : Subgroup G, H.FG → Finite H)
    (D : Subgroup G) (c : ∀ x : G, ∃ g : G, g⁻¹ * x * g ∈ D)
    {x : G} (hx : x ∉ D) :
  let edge (v w : Subgroup G × Subgroup G) :=
    v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
    ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
  ∃ f : ℕ → Subgroup G × Subgroup G, ∀ i, Finite (f i).1 ∧ x ∈ (f i).1 ∧
    (f i).2 = (f i).1 ⊓ D ∧ edge (f i) (f (i+1)) := by
  intro edge
  have b (s : Set G) (t : s.Finite) (_ : s ⊆ (⊤ : Subgroup G)) :
      Finite (Subgroup.closure s) := lf _ ((Subgroup.fg_iff _).mpr ⟨s,rfl,t⟩)
  have t : ∀ y ∈ (⊤ : Subgroup G), ∃ g ∈ (⊤ : Subgroup G), g⁻¹ * y * g ∈ D := by
    intro y _
    obtain ⟨g,h⟩ := c y
    exact ⟨g,Subgroup.mem_top _,h⟩
  let W := {A : Subgroup G // Finite A ∧ x ∈ A}
  let node (a : W) := (a.val,a.val ⊓ D)
  have extend (a : W) : ∃ d : W, edge (node a) (node d) := by
    obtain ⟨B,_,fin,m,e⟩ := extend_trace b t hx le_top a.property.1 a.property.2
    exact ⟨⟨B,fin,m⟩,e⟩
  choose step hs using extend
  obtain ⟨A,_,fa,m⟩ := start_trace b (Subgroup.mem_top x)
  let f : ℕ → W := Nat.rec ⟨A,fa,m⟩ (fun _ a => step a)
  exact ⟨fun i => node (f i),fun i =>
    ⟨(f i).property.1,(f i).property.2,rfl,hs (f i)⟩⟩

/-- Necessity of the finite diagram criterion, even with singleton menus. -/
theorem necessity (h : type_of% @OMA.S_mo_509800.main) : H1 := by
  intro p hp
  obtain ⟨G,inst,lf,_,pg,bad,ig⟩ := h p hp
  unfold InvariablyGenerated at bad
  push Not at bad
  obtain ⟨D,d,c⟩ := bad
  obtain ⟨x,_,out⟩ := missing (lt_top_iff_ne_top.mpr d)
  obtain ⟨f,hf⟩ := path_of_failure lf D c out
  let V := Subgroup G × Subgroup G
  let edge (v w : V) :=
    v.2 < v.1 ∧ w.2 < w.1 ∧ v.1 ≤ w.1 ∧ v.2 = v.1 ⊓ w.2 ∧
    ∀ x ∈ v.1, ∃ g ∈ w.1, g⁻¹ * x * g ∈ w.2
  let R (z : G) (w v : V) := Finite w.1 ∧ z ∉ w.1 ∧ edge v w
  refine ⟨G,inst,fun i => {f i},R,deletion_wf ig,fun n =>
    ⟨f,?_,fun i _ => (hf i).2.2.2⟩⟩
  intro i _
  refine ⟨Finset.mem_singleton_self _,(hf i).1,
    pg.of_injective _ (f i).1.subtype_injective,?_⟩
  exact fun z _ v w b m _ _ e => ⟨finite_sub b (hf i).1,m,e⟩

theorem criterion : H1 ↔ (type_of% @OMA.S_mo_509800.main) :=
  ⟨fun h => realization h compact_menus automatic_perfection,necessity⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_509800.main := by
  exact realization

end OMA.R_mo_509800_R2

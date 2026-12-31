import OMAStatements.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
import Mathlib

-- Credit: @Qwert-ly
-- The periodic orbit and splitting arguments are adapted from R3 by @Deldor14.

/-!
The excess over the triangular bound is a function of the oriented core,
the order and the product of the two complementary degrees. We may minimize
order, then degree, and demand the splitting obstruction for every regular
completion at either extreme degree. The remaining packing questions only
use arcs of the oriented core.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R5
open Finset Function OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open scoped Classical

section
variable {V : Type} [Fintype V] {G : Digraph V}

-- A lifted cycle can revisit the split vertex. Extract a simple cycle
-- inside its own support, so distinct supports stay disjoint.
private theorem extractCycle (loop : ∀ x, ¬ G.Adj x x) (R : V → V → Prop)
    (sub : ∀ x y, R x y → G.Adj x y)
    (start : ∃ x y, R x y) (step : ∀ x y, R x y → ∃ z, R y z) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
      ∀ p ∈ arcSet c, R p.1 p.2 := by
  let S := {x : V // ∃ y, R x y}
  have next : ∀ x : S, ∃ y : S, R x.val y.val := by
    intro x
    obtain ⟨y,h⟩ := x.property
    exact ⟨⟨y,step _ _ h⟩,h⟩
  choose f hf using next
  obtain ⟨x,hx⟩ := start
  let a : S := ⟨x,hx⟩
  have rep : ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
    obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] a)
    rcases h.lt_or_gt with l|l
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,l,e.symm⟩
  obtain ⟨i,j,l,e⟩ := rep
  let b := f^[i] a
  have per : IsPeriodicPt f (j-i) b := by
    change f^[j-i] (f^[i] a) = f^[i] a
    rw [← iterate_add_apply, Nat.sub_add_cancel l.le,e]
  let m := minimalPeriod f b
  have pos : 0 < m := per.minimalPeriod_pos (by omega)
  have two : 2 ≤ m := by
    by_contra h
    have fix : f b = b := minimalPeriod_eq_one_iff_isFixedPt.mp (show m = 1 by omega)
    have z := hf b
    rw [fix] at z
    exact loop _ (sub _ _ z)
  let c : Fin m → V := fun t => (f^[t.val] b).val
  have edges : ∀ t, R (c t) (c (finRotate m t)) := by
    intro t
    have : NeZero m := ⟨by omega⟩
    have rot : (finRotate m t).val = (t.val+1)%m := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one']
      exact (Nat.add_mod_mod _ _ _)
    change R (f^[t.val] b).val (f^[(finRotate m t).val] b).val
    rw [rot, show f^[(t.val+1)%m] b = f^[t.val+1] b from iterate_mod_minimalPeriod_eq,
      iterate_succ_apply']
    exact hf _
  refine ⟨m,c,⟨two,?_,fun t => sub _ _ (edges t)⟩,?_⟩
  · intro s t eq
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := f) (x := b) s.isLt t.isLt).mp (Subtype.ext eq))
  · rintro p ⟨t,rfl⟩
    exact edges t

private theorem liftPacking (v : V) (M : V → V → Prop)
    (loop : ∀ x, ¬ G.Adj x x)
    (legs : ∀ x y, M x y → G.Adj x v ∧ G.Adj v y)
    (row : ∀ x y z, M x y → M x z → y = z)
    (col : ∀ x y z, M x z → M y z → x = y)
    (D : Digraph {x : V // x ≠ v})
    (expand : ∀ a b, D.Adj a b → G.Adj a.val b.val ∨ M a.val b.val)
    {t : ℕ} (len : Fin t → ℕ) (cyc : ∀ j, Fin (len j) → {x : V // x ≠ v})
    (ok : ∀ j, IsDirectedCycle D (cyc j))
    (dis : ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))) :
    ∃ (l : Fin t → ℕ) (c : ∀ j, Fin (l j) → V),
      (∀ j, IsDirectedCycle G (c j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j)) := by
  let W := {x : V // x ≠ v}
  let E := fun (a b : W) (x y : V) =>
    (x = a.val ∧ y = b.val ∧ G.Adj x y) ∨
    (M a.val b.val ∧ ((x = a.val ∧ y = v) ∨ (x = v ∧ y = b.val)))
  have unique : ∀ (a b c d : W) x y, E a b x y → E c d x y → a = c ∧ b = d := by
    intro a b c d x y h g
    by_cases xv : x = v
    · subst x
      simp only [E, Ne.symm a.property, Ne.symm c.property, false_and,
        false_or, true_and] at h g
      obtain ⟨ma,rfl⟩ := h
      obtain ⟨mc,eq⟩ := g
      have e : b = d := Subtype.ext eq
      subst d
      exact ⟨Subtype.ext (col _ _ _ ma mc),rfl⟩
    by_cases yv : y = v
    · subst y
      simp only [E, Ne.symm b.property, Ne.symm d.property, false_and, and_false,
        false_or, and_true, xv, or_false] at h g
      obtain ⟨ma,rfl⟩ := h
      obtain ⟨mc,eq⟩ := g
      have e : a = c := Subtype.ext eq
      subst c
      exact ⟨rfl,Subtype.ext (row _ _ _ ma mc)⟩
    simp only [E,xv,yv,false_and,and_false,or_false] at h g
    exact ⟨Subtype.ext (h.1.symm.trans g.1),Subtype.ext (h.2.1.symm.trans g.2.1)⟩
  let R := fun (j : Fin t) (x y : V) =>
    ∃ a b : W, (a,b) ∈ arcSet (cyc j) ∧ E a b x y
  have one : ∀ j, ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
      ∀ p ∈ arcSet c, R j p.1 p.2 := by
    intro j
    have beginAt : ∀ i : Fin (len j), ∃ z, R j (cyc j i).val z := by
      intro i
      let k := finRotate (len j) i
      rcases expand _ _ ((ok j).2.2 i) with e|e
      · exact ⟨_,_,_,⟨i,rfl⟩,Or.inl ⟨rfl,rfl,e⟩⟩
      · exact ⟨v,cyc j i,cyc j k,⟨i,rfl⟩,Or.inr ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩
    apply extractCycle loop (R j)
    · rintro x y ⟨a,b,_,h⟩
      rcases h with h | ⟨m,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact h.2.2
      · exact (legs _ _ m).1
      · exact (legs _ _ m).2
    · have h := (ok j).1
      exact ⟨_,beginAt ⟨0,by omega⟩⟩
    · rintro x y ⟨a,b,ab,h⟩
      have endAt : ∃ z, R j b.val z := by
        obtain ⟨i,hi⟩ := ab
        have eq : cyc j (finRotate (len j) i) = b := congrArg Prod.snd hi
        rw [← eq]
        exact beginAt _
      rcases h with h | ⟨m,l|l⟩
      · exact h.2.1.symm ▸ endAt
      · rw [l.2]
        exact ⟨b.val,a,b,ab,Or.inr ⟨m,Or.inr ⟨rfl,rfl⟩⟩⟩
      · exact l.2.symm ▸ endAt
  choose l c hc using one
  refine ⟨l,c,fun j => (hc j).1,?_⟩
  intro i j ij
  apply Set.disjoint_left.mpr
  intro p pi pj
  obtain ⟨a,b,ab,h⟩ := (hc i).2 p pi
  obtain ⟨d,e,de,g⟩ := (hc j).2 p pj
  obtain ⟨rfl,rfl⟩ := unique _ _ _ _ _ _ h g
  exact Set.disjoint_left.mp (dis i j ij) ab de

-- Map the new neighbor back to v and keep every old neighbor fixed.
private theorem replaceDegree [DecidableEq V] (v : V) (P Q : V → Prop) [DecidablePred P]
    [DecidablePred Q] (legal : ∀ y, Q y → y ≠ v ∧ ¬ P y)
    (existsQ : P v ↔ ∃ y, Q y) (uniq : ∀ y z, Q y → Q z → y = z) :
    (univ.filter fun y : {x : V // x ≠ v} => P y.val ∨ Q y.val).card =
      (univ.filter P).card := by
  refine card_bij (fun y _ => if Q y.val then v else y.val) ?_ ?_ ?_
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    split
    · exact existsQ.mpr ⟨_,by assumption⟩
    · exact ((mem_filter.mp hy).2).resolve_right (by assumption)
  · intro y _ z _ eq
    apply Subtype.ext
    split at eq <;> split at eq
    · exact uniq _ _ (by assumption) (by assumption)
    · exact (z.property eq.symm).elim
    · exact (y.property eq).elim
    · exact eq
  · intro y hy
    have py := (mem_filter.mp hy).2
    by_cases h : y = v
    · subst y
      obtain ⟨z,hz⟩ := existsQ.mp py
      exact ⟨⟨z,(legal _ hz).1⟩,mem_filter.mpr ⟨mem_univ _,Or.inr hz⟩,if_pos hz⟩
    · have hq : ¬ Q y := fun q => (legal y q).2 py
      exact ⟨⟨y,h⟩,mem_filter.mpr ⟨mem_univ _,Or.inl py⟩,if_neg hq⟩

-- A failed matching gives a rectangle in the adjacency matrix with
-- more than k rows and columns in total, allowing diagonal entries.
private theorem pairing [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (k : ℕ)
    (ho : (univ.filter fun w => G.Adj v w).card = k)
    (hi : (univ.filter fun w => G.Adj w v).card = k)
    (noRect : ¬ ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b) :
    ∃ M : V → V → Prop,
      (∀ a b, M a b → G.Adj a v ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b) ∧
      (∀ a, G.Adj a v → ∃ b, M a b) ∧ (∀ b, G.Adj v b → ∃ a, M a b) ∧
      (∀ x y z, M x y → M x z → y = z) ∧ (∀ x y z, M x z → M y z → x = y) := by
  let I := univ.filter fun w => G.Adj w v
  let O := univ.filter fun w => G.Adj v w
  let T := fun a : I => O.filter fun b => a.val ≠ b ∧ ¬ G.Adj a.val b
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion T).card := by
    intro S
    by_contra bad
    have sub : S.biUnion T ⊆ O := by
      intro b hb
      obtain ⟨a,_,t⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp t).1
    apply noRect
    refine ⟨S.image Subtype.val,O \ S.biUnion T,?_,?_,?_,?_⟩
    · intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp x.property).2
    · intro b hb
      exact (mem_filter.mp (mem_sdiff.mp hb).1).2
    · rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset sub]
      have h : O.card = k := ho
      omega
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨ob,nb⟩ := mem_sdiff.mp hb
      by_contra! h
      exact nb (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ob,h⟩⟩)
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have onto : univ.image f = O := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp (hf x)).1
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
      exact le_of_eq (ho.trans hi.symm)
  refine ⟨fun a b => ∃ x : I, x.val = a ∧ f x = b,?_,?_,?_,?_,?_⟩
  · rintro a b ⟨x,rfl,rfl⟩
    obtain ⟨o,other⟩ := mem_filter.mp (hf x)
    exact ⟨(mem_filter.mp x.property).2,(mem_filter.mp o).2,other⟩
  · intro a ha
    let x : I := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    exact ⟨f x,x,rfl,rfl⟩
  · intro b hb
    have mem : b ∈ O := mem_filter.mpr ⟨mem_univ _,hb⟩
    rw [← onto] at mem
    obtain ⟨a,_,rfl⟩ := mem_image.mp mem
    exact ⟨a.val,a,rfl,rfl⟩
  · rintro x y z ⟨a,rfl,rfl⟩ ⟨b,e,rfl⟩
    exact congrArg f (Subtype.ext e.symm)
  · rintro x y z ⟨a,rfl,rfl⟩ ⟨b,rfl,e⟩
    exact congrArg Subtype.val (inj e.symm)

end

section
variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev Arcs (V : Type) := Finset (V × V)

private noncomputable def edges (G : Digraph V) : Arcs V := univ.filter fun p => G.Adj p.1 p.2

omit [DecidableEq V] in
@[simp] theorem edge_mem {G : Digraph V} {p : V × V} :
    p ∈ edges G ↔ G.Adj p.1 p.2 := by simp [edges]

private def Packs (G : Digraph V) (t : ℕ) : Prop :=
  ∃ (l : Fin t → ℕ) (c : ∀ j, Fin (l j) → V),
    (∀ j, IsDirectedCycle G (c j)) ∧
    ∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j))

private def weight (x : V) (p : V × V) : ℤ :=
  (if p.1 = x then 1 else 0) - (if p.2 = x then 1 else 0)

private def Balanced (A : Arcs V) : Prop := ∀ x, ∑ p ∈ A, weight x p = 0

private def Valid (E : Arcs V) (P : Finset (Arcs V)) : Prop :=
  (∀ A ∈ P, A ⊆ E ∧ A.Nonempty ∧ Balanced A) ∧
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

private noncomputable def capacity (E : Arcs V) : ℕ :=
  (univ.filter (Valid E)).sup card

omit [Fintype V] in
private theorem apart {P : Finset (Arcs V)} {E A B : Arcs V} (h : Valid E P)
    (a : A ∈ P) (b : B ∈ P) {p} (pa : p ∈ A) (pb : p ∈ B) : A = B :=
  Classical.byContradiction fun ne => disjoint_left.mp (h.2 A a B b ne) pa pb

private theorem bound {E : Arcs V} {P : Finset (Arcs V)} (h : Valid E P) :
    P.card ≤ capacity E :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_univ P,h⟩)

private theorem best (E : Arcs V) : ∃ P, Valid E P ∧ P.card = capacity E := by
  let S := univ.filter (Valid E)
  have hn : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Valid]⟩⟩
  obtain ⟨P,hP,m⟩ := exists_max_image S card hn
  have v := (mem_filter.mp hP).2
  exact ⟨P,v,le_antisymm (bound v) (Finset.sup_le m)⟩

omit [Fintype V] in
private theorem addBlock {E A : Arcs V} {P : Finset (Arcs V)}
    (h : Valid E P) (sub : A ⊆ E) (ne : A.Nonempty) (bal : Balanced A)
    (d : ∀ B ∈ P, Disjoint A B) :
    Valid E (insert A P) ∧ (insert A P).card = P.card + 1 := by
  have na : A ∉ P := fun a => ne.ne_empty (disjoint_self.mp (d _ a))
  refine ⟨⟨?_,?_⟩,card_insert_of_notMem na⟩
  · intro B hb
    rcases mem_insert.mp hb with rfl|b
    · exact ⟨sub,ne,bal⟩
    · exact h.1 _ b
  · intro B hb C hc bc
    rcases mem_insert.mp hb with rfl|b <;> rcases mem_insert.mp hc with rfl|c
    · exact (bc rfl).elim
    · exact d _ c
    · exact (d _ b).symm
    · exact h.2 _ b _ c bc

private theorem cycleBlock {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (h : IsDirectedCycle G c) :
    ∃ A : Arcs V, A ⊆ edges G ∧ A.Nonempty ∧ Balanced A ∧ ∀ p, p ∈ A ↔ p ∈ arcSet c := by
  let f := fun i => (c i,c (finRotate m i))
  have hi : Injective f := fun _ _ e => h.2.1 (congrArg Prod.fst e)
  have hm := h.1
  refine ⟨univ.image f,?_,⟨_,mem_image_of_mem f (mem_univ (⟨0,by omega⟩ : Fin m))⟩,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact edge_mem.mpr (h.2.2 i)
  · intro x
    rw [sum_image hi.injOn]
    simp only [f,weight,sum_sub_distrib,sub_eq_zero]
    exact (Equiv.sum_comp (finRotate m) (fun i => if c i = x then (1 : ℤ) else 0)).symm
  · intro p
    simp [arcSet,f]

private theorem family {G : Digraph V} {t : ℕ} {l : Fin t → ℕ}
    {c : ∀ i, Fin (l i) → V} (ok : ∀ j, IsDirectedCycle G (c j))
    (dis : ∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j))) :
    ∃ A : Fin t → Arcs V, (∀ i p, p ∈ A i ↔ p ∈ arcSet (c i)) ∧
      Valid (edges G) (univ.image A) ∧ (univ.image A).card = t := by
  choose A ha using fun j => cycleBlock (ok j)
  have d : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j ne
    exact disjoint_left.mpr fun {p} a b => Set.disjoint_left.mp (dis i j ne)
      (((ha i).2.2.2 p).mp a) (((ha j).2.2.2 p).mp b)
  have inj : Injective A := by
    intro i j e
    by_contra ne
    have dd := d i j ne
    rw [← e] at dd
    exact (ha i).2.1.ne_empty (disjoint_self.mp dd)
  have v : Valid (edges G) (univ.image A) := by
    constructor
    · intro B b
      obtain ⟨i,_,rfl⟩ := mem_image.mp b
      exact ⟨(ha i).1,(ha i).2.1,(ha i).2.2.1⟩
    · intro B b C a ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp b
      obtain ⟨j,_,rfl⟩ := mem_image.mp a
      exact d i j fun e => ne (congrArg A e)
  exact ⟨A,fun i => (ha i).2.2.2,v,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]⟩

private theorem cover_blocks {E : Arcs V} {P : Finset (Arcs V)} (be : Balanced E)
    (v : Valid E P) (sz : P.card = capacity E) : E ⊆ P.biUnion id := by
  let U := P.biUnion id
  have sub : U ⊆ E := by
    intro p hp
    obtain ⟨A,a,ha⟩ := mem_biUnion.mp hp
    exact (v.1 _ a).1 ha
  have dis : Set.PairwiseDisjoint (↑P) id := fun A a B b ne => v.2 A a B b ne
  have bal : Balanced (E \ U) := by
    intro x
    have bu : ∑ p ∈ U, weight x p = 0 := by
      unfold U
      rw [sum_biUnion dis]
      exact sum_eq_zero fun A a => (v.1 _ a).2.2 x
    have eq := sum_sdiff (f := weight x) sub
    rw [bu,be x,add_zero] at eq
    exact eq
  intro p hp
  by_contra no
  have d : ∀ A ∈ P, Disjoint (E \ U) A := by
    intro A a
    exact disjoint_left.mpr fun {q} qd qa =>
      (mem_sdiff.mp qd).2 (mem_biUnion.mpr ⟨A,a,qa⟩)
  obtain ⟨w,e⟩ := addBlock v sdiff_subset ⟨p,mem_sdiff.mpr ⟨hp,no⟩⟩ bal d
  have := bound w
  omega

/-- A maximum packing covers every arc whenever the ambient arcs balance. -/
theorem covers {G : Digraph V} (be : Balanced (edges G)) {t : ℕ}
    (sz : t = capacity (edges G)) {l : Fin t → ℕ} {c : ∀ i, Fin (l i) → V}
    (ok : ∀ j, IsDirectedCycle G (c j))
    (dis : ∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j))) :
    ∀ p ∈ edges G, ∃ i, p ∈ arcSet (c i) := by
  obtain ⟨A,mem,v,e⟩ := family ok dis
  intro p hp
  obtain ⟨B,b,pb⟩ := mem_biUnion.mp (cover_blocks be v (e.trans sz) hp)
  obtain ⟨i,_,rfl⟩ := mem_image.mp b
  exact ⟨i,(mem i p).mp pb⟩

theorem packs_iff (G : Digraph V) (loop : ∀ x, ¬ G.Adj x x) (t : ℕ) :
    Packs G t ↔ t ≤ capacity (edges G) := by
  constructor
  · rintro ⟨l,c,ok,dis⟩
    obtain ⟨A,_,v,e⟩ := family ok dis
    exact e ▸ bound v
  · intro ht
    obtain ⟨P,hP,e⟩ := best (edges G)
    have sz : Fintype.card (Fin t) ≤ Fintype.card P := by simpa [e] using ht
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le sz
    have one : ∀ j, ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
        ∀ p ∈ arcSet c, p ∈ (f j).val := by
      intro j
      obtain ⟨s,⟨⟨a,b⟩,ab⟩,bal⟩ := hP.1 _ (f j).property
      apply extractCycle loop (fun x y => (x,y) ∈ (f j).val)
        (fun _ _ h => edge_mem.mp (s h)) ⟨a,b,ab⟩
      intro x y xy
      by_contra! no
      have neg : ∑ p ∈ (f j).val, weight y p < 0 := by
        apply sum_neg' _ ⟨(x,y),xy,?_⟩
        · rintro ⟨u,w⟩ hw
          have n : u ≠ y := by rintro rfl; exact no w hw
          simp only [weight,n,↓reduceIte]
          split <;> norm_num
        · have n : x ≠ y := by rintro rfl; exact no _ xy
          simp [weight,n]
      exact (ne_of_lt neg) (bal y)
    choose l c hc using one
    refine ⟨l,c,fun j => (hc j).1,?_⟩
    intro i j ne
    exact Set.disjoint_left.mpr fun {p} a b => ne (f.injective (Subtype.ext
      (apart hP (f i).property (f j).property ((hc i).2 p a) ((hc j).2 p b))))

omit [Fintype V] in
private theorem pared {E D : Arcs V} {P Q : Finset (Arcs V)}
    (v : Valid E P) (sub : Q ⊆ P) (avoid : ∀ C ∈ Q, ∀ p ∈ C, p ∉ D) :
    Valid (E \ D) Q := by
  refine ⟨fun C c => ⟨?_,(v.1 C (sub c)).2⟩,fun A a B b => v.2 _ (sub a) _ (sub b)⟩
  exact fun p hp => mem_sdiff.mpr ⟨(v.1 C (sub c)).1 hp,avoid C c p hp⟩

omit [Fintype V] in
private theorem joinBlocks {A B D : Arcs V} (ba : Balanced A) (bb : Balanced B)
    (bd : Balanced D) (dis : Disjoint A B) (sub : D ⊆ A ∪ B) :
    Balanced ((A ∪ B) \ D) := by
  intro x
  have h := sum_sdiff (f := weight x) sub
  rw [bd x,sum_union dis,ba x,bb x] at h
  simpa using h

private theorem removePair (E : Arcs V) (p q : V × V) (hp : p ∈ E) (hq : q ∈ E)
    (bd : Balanced {p,q}) (nz : ¬ Balanced {p}) :
    capacity E = capacity (E \ {p,q}) + 1 := by
  let D : Arcs V := {p,q}
  apply le_antisymm
  · obtain ⟨P,v,e⟩ := best E
    let T := P.filter fun A => p ∈ A ∨ q ∈ A
    let R := P \ T
    have tr : T ⊆ P := filter_subset _ _
    have size : R.card + T.card = capacity E := (card_sdiff_add_card_eq_card tr).trans e
    have r : R ⊆ P := sdiff_subset
    have avoid : ∀ C ∈ R, ∀ a ∈ C, a ∉ D := by
      intro C c a ha ad
      obtain ⟨cp,ct⟩ := mem_sdiff.mp c
      apply ct
      apply mem_filter.mpr
      refine ⟨cp,?_⟩
      simp only [D,mem_insert,mem_singleton] at ad
      rcases ad with rfl|rfl
      · exact Or.inl ha
      · exact Or.inr ha
    have vr := pared v r avoid
    by_cases small : T.card ≤ 1
    · have br : R.card ≤ capacity (E \ {p,q}) := bound vr
      omega
    have both : ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ p ∈ A ∧ q ∈ B := by
      by_contra no
      apply small
      apply card_le_one.mpr
      intro A a B b
      obtain ⟨ap,aa⟩ := mem_filter.mp a
      obtain ⟨bp,bb⟩ := mem_filter.mp b
      by_contra ne
      rcases aa with pa|qa <;> rcases bb with pb|qb
      · exact ne (apart v ap bp pa pb)
      · exact no ⟨A,ap,B,bp,ne,pa,qb⟩
      · exact no ⟨B,bp,A,ap,Ne.symm ne,pb,qa⟩
      · exact ne (apart v ap bp qa qb)
    obtain ⟨A,a,B,b,ne,pa,qb⟩ := both
    have tt : T ⊆ {A,B} := by
      intro C c
      obtain ⟨cp,cc⟩ := mem_filter.mp c
      simp only [mem_insert,mem_singleton]
      exact cc.imp (fun pc => apart v cp a pc pa) (fun qc => apart v cp b qc qb)
    have two : T.card ≤ 2 := (card_le_card tt).trans (by simp [ne])
    have dis := v.2 _ a _ b ne
    have ds : D ⊆ A ∪ B := by simp [D,Finset.subset_iff,pa,qb]
    have nb : ((A ∪ B) \ D).Nonempty := by
      by_contra h
      have sub := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)
      have eq : A = {p} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr pa)
        intro x hx
        have hd := sub (mem_union_left B hx)
        simp only [D,mem_insert,mem_singleton] at hd
        exact mem_singleton.mpr (hd.resolve_right (fun eq => disjoint_left.mp dis hx (eq.symm ▸ qb)))
      exact nz (eq ▸ (v.1 A a).2.2)
    have sub : (A ∪ B) \ D ⊆ E \ D :=
      fun x hx => mem_sdiff.mpr ⟨union_subset (v.1 A a).1 (v.1 B b).1 (mem_sdiff.mp hx).1,
        (mem_sdiff.mp hx).2⟩
    have dd : ∀ C ∈ R, Disjoint ((A ∪ B) \ D) C := by
      intro C c
      have ac : A ≠ C := by rintro rfl; exact avoid _ c _ pa (by simp [D])
      have bc : B ≠ C := by rintro rfl; exact avoid _ c _ qb (by simp [D])
      exact Disjoint.mono_left sdiff_subset
        (disjoint_union_left.mpr ⟨v.2 _ a _ (r c) ac,v.2 _ b _ (r c) bc⟩)
    obtain ⟨vv,sz⟩ := addBlock vr sub nb (joinBlocks (v.1 A a).2.2 (v.1 B b).2.2 bd dis ds) dd
    have br : R.card + 1 ≤ capacity (E \ {p,q}) := sz ▸ bound vv
    omega
  · obtain ⟨P,v,e⟩ := best (E \ D)
    have w : Valid E P := ⟨fun A a => ⟨(v.1 A a).1.trans sdiff_subset,(v.1 A a).2⟩,v.2⟩
    obtain ⟨vv,sz⟩ := addBlock w (show D ⊆ E by simp [D,Finset.subset_iff,hp,hq])
      ⟨p,by simp [D]⟩ bd (fun B b => disjoint_left.mpr fun {_} d h => (mem_sdiff.mp ((v.1 B b).1 h)).2 d)
    rw [e] at sz
    exact sz ▸ bound vv

private def core (E : Arcs V) := E.filter fun p => p.swap ∉ E

private def digons (E : Arcs V) := (E.card - (core E).card) / 2

theorem peel (E : Arcs V) (loop : ∀ x, (x,x) ∉ E) :
    capacity E = digons E + capacity (core E) ∧
    E.card = 2 * digons E + (core E).card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : ∃ p ∈ E, Prod.swap p ∈ E
    · obtain ⟨⟨x,y⟩,a,b⟩ := h
      change (y,x) ∈ E at b
      have xy : x ≠ y := by rintro rfl; exact loop _ a
      let D : Arcs V := {(x,y),(y,x)}
      have sub : D ⊆ E := by simp [D,Finset.subset_iff,a,b]
      have sz := card_sdiff_add_card_eq_card sub
      have d2 : D.card = 2 := by simp [D,xy]
      rw [d2] at sz
      have lt : E \ D ⊂ E := ⟨sdiff_subset, fun e =>
        (mem_sdiff.mp (e a)).2 (by simp [D])⟩
      obtain ⟨i,j⟩ := ih _ lt (fun z hz => loop z (mem_sdiff.mp hz).1)
      have same : core (E \ D) = core E := by
        ext ⟨u,v⟩
        simp only [core,D,mem_filter,mem_sdiff,mem_insert,mem_singleton,Prod.mk.injEq,Prod.swap_prod_mk]
        grind
      have drop : capacity E = capacity (E \ D) + 1 := by
        apply removePair E _ _ a b
        · intro z
          rw [sum_insert (by simp [xy]),sum_singleton]
          simp only [weight]
          ring
        · intro hh
          have := hh x
          rw [sum_singleton] at this
          simp [weight,xy.symm] at this
      rw [same] at i j
      have dd : digons E = digons (E \ D) + 1 := by unfold digons at *; omega
      omega
    · have eq : core E = E := filter_true_of_mem fun p a b => h ⟨p,a,b⟩
      simp [digons,eq]

private def rev (E : Arcs V) : Arcs V := E.image Prod.swap

omit [Fintype V] in
@[simp] theorem mem_rev {p : V × V} {E : Arcs V} : p ∈ rev E ↔ p.swap ∈ E := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    simpa using ha
  · intro h
    exact mem_image.mpr ⟨_,h,Prod.swap_swap p⟩

omit [Fintype V] in
@[simp] theorem rev_rev (E : Arcs V) : rev (rev E) = E := by ext; simp
omit [Fintype V] in
@[simp] theorem rev_size (E : Arcs V) : (rev E).card = E.card :=
  card_image_of_injective _ (Equiv.prodComm V V).injective

private theorem rev_le (E : Arcs V) : capacity E ≤ capacity (rev E) := by
  obtain ⟨P,v,sz⟩ := best E
  have valid : Valid (rev E) (P.image rev) := by
    constructor
    · intro B b
      obtain ⟨A,a,rfl⟩ := mem_image.mp b
      obtain ⟨s,⟨p,hp⟩,bal⟩ := v.1 _ a
      refine ⟨image_subset_image s,⟨_,mem_image_of_mem Prod.swap hp⟩,?_⟩
      intro x
      unfold rev
      have inj : Injective (Prod.swap : V × V → V × V) := (Equiv.prodComm V V).injective
      rw [sum_image inj.injOn]
      have flip : ∀ p : V × V, weight x p.swap = -weight x p := by
        intro p
        simp [weight]
      simp_rw [flip,sum_neg_distrib,bal x,neg_zero]
    · intro A a B b ne
      obtain ⟨C,c,rfl⟩ := mem_image.mp a
      obtain ⟨D,d,rfl⟩ := mem_image.mp b
      exact disjoint_left.mpr fun {_} pc pd => ne (congrArg rev
        (apart v c d (mem_rev.mp pc) (mem_rev.mp pd)))
  have inj : Injective (rev (V := V)) := Function.LeftInverse.injective rev_rev
  have h := bound valid
  rw [card_image_of_injective _ inj,sz] at h
  exact h

@[simp] theorem rev_capacity (E : Arcs V) : capacity (rev E) = capacity E :=
  le_antisymm (by simpa using rev_le (rev E)) (rev_le _)

private structure Regular (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  loop : ∀ v, ¬ G.Adj v v
  outdeg : ∀ v, (univ.filter fun w => G.Adj v w).card = k
  indeg : ∀ v, (univ.filter fun w => G.Adj w v).card = k

private def complG (G : Digraph V) : Digraph V := ⟨fun x y => x ≠ y ∧ ¬ G.Adj x y⟩

variable {G : Digraph V} [DecidableRel G.Adj] {k : ℕ}

theorem regular_balanced (h : Regular G k) : Balanced (edges G) := by
  intro x
  have ee : edges G = univ.filter (fun p : V × V => G.Adj p.1 p.2) := by ext; simp
  rw [ee]
  rw [sum_filter,← univ_product_univ,sum_product]
  have splitWeight : ∀ a b : V, (if G.Adj a b then weight x (a,b) else 0) =
      (if a = x then (if G.Adj a b then (1 : ℤ) else 0) else 0) -
      (if b = x then (if G.Adj a b then (1 : ℤ) else 0) else 0) := by
    intro a b
    by_cases r : G.Adj a b <;> simp [weight,r]
  simp only [splitWeight,sum_sub_distrib]
  rw [sum_comm (f := fun a b => if a = x then (if G.Adj a b then (1 : ℤ) else 0) else 0)]
  simp only [sum_ite_eq',mem_univ,↓reduceIte,sum_boole,h.outdeg,h.indeg,sub_self]

omit [DecidableEq V] in
private theorem count_edges (h : Regular G k) : (edges G).card = Fintype.card V * k := by
  have ee : edges G = univ.filter (fun p : V × V => G.Adj p.1 p.2) := by ext; simp
  rw [ee]
  rw [card_filter,← univ_product_univ,sum_product]
  calc
    _ = ∑ _ : V, k := by
      apply sum_congr rfl
      intro x _
      simpa only [card_filter] using h.outdeg x
    _ = _ := by simp

omit [DecidableEq V] in
private theorem same_filter (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (e : ∀ y, P y ↔ Q y) : univ.filter P = univ.filter Q := by
  ext y
  simp only [mem_filter,e]

private theorem missing (x : V) (P : V → Prop) [DecidablePred P] (no : ¬ P x)
    (deg : (univ.filter P).card = k) :
    (univ.filter (fun y => x ≠ y ∧ ¬ P y)).card + k + 1 = Fintype.card V := by
  let S := univ.filter fun y => ¬ P y
  have a : x ∈ S := mem_filter.mpr ⟨mem_univ _,no⟩
  have e : (univ.filter (fun y => x ≠ y ∧ ¬ P y)) = S.erase x := by
    ext y
    simp [S,ne_comm]
  rw [e]
  have t : k + S.card = Fintype.card V := by
    rw [← deg,← card_univ]
    exact card_filter_add_card_filter_not P
  have := card_erase_add_one a
  omega

variable [Nonempty V]

theorem complement (h : Regular G k) :
    ∃ l, k + l + 1 = Fintype.card V ∧ Regular (complG G) l ∧
      core (edges (complG G)) = rev (core (edges G)) := by
  let l := Fintype.card V - k - 1
  have out := fun x => missing x (G.Adj x) (h.loop x) (h.outdeg x)
  have sz : k + l + 1 = Fintype.card V := by
    have := out (Classical.arbitrary V)
    unfold l
    omega
  refine ⟨l,sz,⟨fun _ a => a.1 rfl,?_,?_⟩,?_⟩
  · intro x
    have z := out x
    have e : (univ.filter (fun y => (complG G).Adj x y)) =
        univ.filter (fun y => x ≠ y ∧ ¬ G.Adj x y) := by
      exact same_filter (fun y => (complG G).Adj x y)
        (fun y => x ≠ y ∧ ¬ G.Adj x y) (fun _ => Iff.rfl)
    rw [e]
    omega
  · intro x
    have z := missing x (fun y => G.Adj y x) (h.loop x) (h.indeg x)
    have e : (univ.filter (fun y => (complG G).Adj y x)) =
        univ.filter (fun y => x ≠ y ∧ ¬ G.Adj y x) := by
      ext y
      simp [complG,ne_comm]
    rw [e]
    omega
  · ext ⟨x,y⟩
    by_cases e : x = y
    · subst y
      simp [core,complG]
    · simp [core,complG,e,Ne.symm e,and_comm]

omit [Nonempty V] in
private theorem totals (h : Regular G k) :
    capacity (edges G) = digons (edges G) + capacity (core (edges G)) ∧
    Fintype.card V * k = 2 * digons (edges G) + (core (edges G)).card := by
  have p := peel (edges G) (fun x a => h.loop x (edge_mem.mp a))
  rw [← count_edges h]
  exact p

private theorem twice (k : ℕ) : 2 * (k+1).choose 2 = (k+1)*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ (k+1) 1,Nat.choose_one_right,mul_add,ih]
    ring

omit [Nonempty V] in
/-- A regular completion of an oriented core meets the bound precisely when
the core can pay for its arcs in excess of the product of the degrees. -/
theorem criterion (h : Regular G k) {l : ℕ} (sz : k + l + 1 = Fintype.card V) :
    Packs G ((k+1).choose 2) ↔
      (core (edges G)).card ≤ k * l + 2 * capacity (core (edges G)) := by
  obtain ⟨a,b⟩ := totals h
  have ar : Fintype.card V * k = 2 * (k+1).choose 2 + k*l := by
    rw [twice,← sz]
    ring
  rw [packs_iff G h.loop]
  omega

/-- Subtraction-free form of the exact deficit identity for complementary graphs. -/
theorem complement_identity (h : Regular G k) :
    ∃ l, k + l + 1 = Fintype.card V ∧ Regular (complG G) l ∧
      capacity (edges G) + digons (edges (complG G)) =
        capacity (edges (complG G)) + digons (edges G) ∧
      digons (edges G) + (l+1).choose 2 = digons (edges (complG G)) + (k+1).choose 2 ∧
      capacity (edges G) + (l+1).choose 2 = capacity (edges (complG G)) + (k+1).choose 2 ∧
      (Packs G ((k+1).choose 2) ↔ Packs (complG G) ((l+1).choose 2)) := by
  obtain ⟨l,sz,c,e⟩ := complement h
  obtain ⟨a,b⟩ := totals h
  obtain ⟨u,w⟩ := totals c
  rw [e,rev_capacity] at u
  rw [e,rev_size] at w
  have ar : Fintype.card V * k + 2 * (l+1).choose 2 =
      Fintype.card V * l + 2 * (k+1).choose 2 := by
    rw [twice,twice,← sz]
    ring
  refine ⟨l,sz,c,by omega,by omega,by omega,?_⟩
  rw [packs_iff G h.loop,packs_iff _ c.loop]
  omega

private def Blocked (G : Digraph V) (k : ℕ) : Prop :=
  ∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
    k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b

private def Smaller (n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (D : Digraph W)
    [DecidableRel D.Adj] (d : ℕ), Fintype.card W ≤ n → Regular D d → Packs D ((d+1).choose 2)

omit [Nonempty V] in
private theorem obstruct {n : ℕ} (ih : Smaller n) (size : Fintype.card V ≤ n+1)
    (h : Regular G k) (pos : 0 < k) (bad : ¬ Packs G ((k+1).choose 2)) :
    Blocked G k := by
  have loop := h.loop
  have ho := h.outdeg
  have hi := h.indeg
  by_contra rect
  apply bad
  obtain ⟨v,fail⟩ := not_forall.mp rect
  obtain ⟨M,legal,fromIn,toOut,row,col⟩ := pairing v k (ho v) (hi v) fail
  let W := {x : V // x ≠ v}
  have ne : Nonempty W := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (univ.filter fun w => G.Adj v w).card by
      rw [ho]; exact pos)
    exact ⟨⟨b,fun e => loop v (e ▸ (mem_filter.mp hb).2)⟩⟩
  have smaller : Fintype.card W ≤ n := by
    have h : Fintype.card W < Fintype.card V :=
      Fintype.card_subtype_lt (p := fun x => x ≠ v) (x := v) (by simp)
    omega
  let D : Digraph W := ⟨fun a b => G.Adj a.val b.val ∨ M a.val b.val⟩
  have dl : ∀ a, ¬ D.Adj a a := by
    intro a h
    exact Or.elim h (loop _) (fun m => (legal _ _ m).2.2.1 rfl)
  have outD : ∀ a, (univ.filter fun b => D.Adj a b).card = k := by
    intro a
    have h := replaceDegree v (G.Adj a.val) (M a.val)
      (fun y m => ⟨fun e => loop v (e ▸ (legal _ _ m).2.1), (legal _ _ m).2.2.2⟩)
      ⟨fromIn _,fun ⟨_,m⟩ => (legal _ _ m).1⟩ (row _)
    exact h.trans (ho a.val)
  have inD : ∀ b, (univ.filter fun a => D.Adj a b).card = k := by
    intro b
    have h := replaceDegree v (fun a => G.Adj a b.val) (fun a => M a b.val)
      (fun x m => ⟨fun e => loop v (e ▸ (legal _ _ m).1), (legal _ _ m).2.2.2⟩)
      ⟨toOut _,fun ⟨_,m⟩ => (legal _ _ m).2.1⟩ (fun x y => col x y b.val)
    exact h.trans (hi b.val)
  obtain ⟨len,cyc,ok,dis⟩ := ih W D k smaller ⟨dl,outD,inD⟩
  exact liftPacking v M loop
    (fun x y m => ⟨(legal x y m).1,(legal x y m).2.1⟩)
    row col D (fun _ _ h => h) len cyc ok dis


/-- All regular realizations of the same one-way arcs, in either direction. -/
private def Realizes (F : Digraph V) [DecidableRel F.Adj] (d : ℕ) (E : Arcs V) : Prop :=
  Regular F d ∧ (core (edges F) = E ∨ core (edges F) = rev E)

/-- The extreme degrees must obstruct splitting for every realization.
In particular this tests both the original graph and its loopless complement. -/
private def Extreme (E : Arcs V) (k l : ℕ) : Prop :=
  ∀ (F : Digraph V) [DecidableRel F.Adj] (d : ℕ), Realizes F d E →
    k ≤ d ∧ d ≤ l ∧ ((d = k ∨ d = l) → Blocked F d)

private theorem flipRealization {F : Digraph V} [DecidableRel F.Adj] {d : ℕ} {E : Arcs V}
    (r : Realizes F d E) :
    ∃ m, d + m + 1 = Fintype.card V ∧ Realizes (complG F) m E := by
  obtain ⟨m,sz,h,e⟩ := complement r.1
  refine ⟨m,sz,h,?_⟩
  rcases r.2 with a|a
  · exact Or.inr (by rw [e,a])
  · exact Or.inl (by rw [e,a,rev_rev])

omit [Nonempty V] in
private theorem transfer {F : Digraph V} [DecidableRel F.Adj] {d m : ℕ} {E : Arcs V}
    (r : Realizes F d E) (sz : d + m + 1 = Fintype.card V)
    (pack : Packs F ((d+1).choose 2)) :
    E.card ≤ d*m + 2 * capacity E := by
  have q := (criterion r.1 sz).mp pack
  rcases r.2 with e|e
  · rwa [e] at q
  · rwa [e,rev_size,rev_capacity] at q

private theorem extreme_of_bad {l n : ℕ} (ih : Smaller n) (size : Fintype.card V ≤ n+1)
    (h : Regular G k) (sz : k+l+1 = Fintype.card V) (pos : 0 < k)
    (bad : ¬ Packs G ((k+1).choose 2))
    (prev : ∀ d < k, ∀ (F : Digraph V) [DecidableRel F.Adj],
      Regular F d → Packs F ((d+1).choose 2)) :
    k ≤ l ∧ Extreme (core (edges G)) k l := by
  have low : k ≤ l := by
    by_contra! lt
    obtain ⟨m,s,c,_,_,_,eq⟩ := complement_identity h
    exact bad (eq.mpr (prev m (by omega) _ c))
  have lower : ∀ (F : Digraph V) [DecidableRel F.Adj] (d : ℕ),
      Realizes F d (core (edges G)) → k ≤ d := by
    intro F _ d r
    by_contra! lt
    obtain ⟨m,s,_⟩ := complement r.1
    have a := transfer r s (prev d lt _ r.1)
    have le : d*m ≤ k*l := by
      have e : m = l + (k-d) := by omega
      rw [e,mul_add]
      have t := Nat.mul_le_mul_right (k-d) (show d ≤ l by omega)
      have u : k*l = d*l + l*(k-d) := by
        rw [mul_comm d,← mul_add,Nat.add_sub_of_le lt.le,mul_comm]
      omega
    exact bad ((criterion h sz).mpr (a.trans (Nat.add_le_add_right le _)))
  refine ⟨low,?_⟩
  intro F _ d r
  obtain ⟨m,s,t⟩ := flipRealization r
  have lo := lower F d r
  have hi := lower _ _ t
  refine ⟨lo,by omega,?_⟩
  intro endpt
  apply obstruct ih size r.1 (by omega)
  intro pack
  have a := transfer r s pack
  apply bad
  apply (criterion h sz).mpr
  have eq : d*m = k*l := by
    rcases endpt with e|e
    · rw [e,show m = l by omega]
    · rw [e,show m = k by omega,mul_comm]
  rwa [eq] at a

end

/-- Middle degree, including regular tournaments. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    let oneWay := fun F : Digraph V =>
      let S := Finset.univ.filter fun p : V × V => F.Adj p.1 p.2
      S.filter fun p => p.swap ∉ S
    let E := oneWay G
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter fun w => G.Adj v w).card = k) →
    (∀ v, (Finset.univ.filter fun w => G.Adj w v).card = k) →
    0 < k → k + k + 1 = Fintype.card V →
    (∀ (F : Digraph V) [DecidableRel F.Adj] (d : ℕ),
      (∀ v, ¬ F.Adj v v) →
      (∀ v, (Finset.univ.filter fun w => F.Adj v w).card = d) →
      (∀ v, (Finset.univ.filter fun w => F.Adj w v).card = d) →
      (oneWay F = E ∨ oneWay F = E.image Prod.swap) →
      k ≤ d ∧ d ≤ k ∧ (d = k →
        ∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, F.Adj a v) ∧ (∀ b ∈ B, F.Adj v b) ∧
          d < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ F.Adj a b)) →
    k * k < E.card →
    ∃ P : Finset (Finset (V × V)),
      ((∀ A ∈ P, A ⊆ E ∧ A.Nonempty ∧ ∀ x : V,
        ∑ p ∈ A, ((if p.1 = x then (1 : ℤ) else 0) - (if p.2 = x then 1 else 0)) = 0) ∧
       ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      E.card ≤ k * k + 2 * P.card

/-- Strictly below the middle degree, with the smallest possible regular
completion degree for the given core. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k l : ℕ),
    let oneWay := fun F : Digraph V =>
      let S := Finset.univ.filter fun p : V × V => F.Adj p.1 p.2
      S.filter fun p => p.swap ∉ S
    let E := oneWay G
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter fun w => G.Adj v w).card = k) →
    (∀ v, (Finset.univ.filter fun w => G.Adj w v).card = k) →
    0 < k → k < l → k + l + 1 = Fintype.card V →
    (∀ (F : Digraph V) [DecidableRel F.Adj] (d : ℕ),
      (∀ v, ¬ F.Adj v v) →
      (∀ v, (Finset.univ.filter fun w => F.Adj v w).card = d) →
      (∀ v, (Finset.univ.filter fun w => F.Adj w v).card = d) →
      (oneWay F = E ∨ oneWay F = E.image Prod.swap) →
      k ≤ d ∧ d ≤ l ∧ ((d = k ∨ d = l) →
        ∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, F.Adj a v) ∧ (∀ b ∈ B, F.Adj v b) ∧
          d < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ F.Adj a b)) →
    k * l < E.card →
    ∃ P : Finset (Finset (V × V)),
      ((∀ A ∈ P, A ⊆ E ∧ A.Nonempty ∧ ∀ x : V,
        ∑ p ∈ A, ((if p.1 = x then (1 : ℤ) else 0) - (if p.2 = x then 1 else 0)) = 0) ∧
       ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      E.card ≤ k * l + 2 * P.card

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs.main := by
  intro mid sparse
  suffices all : ∀ n, Smaller n by
    intro V _ _ _ G _ k loop ho hi
    exact all (Fintype.card V) V G k le_rfl ⟨loop,ho,hi⟩
  intro n
  induction n with
  | zero =>
    intro V _ _ _ G _ k size
    have := Fintype.card_pos (α := V)
    omega
  | succ n ih =>
    intro V _ _ _ F _ d size
    suffices go : ∀ k, ∀ (G : Digraph V) [DecidableRel G.Adj],
        Regular G k → Packs G ((k+1).choose 2) from go d F
    intro k
    induction k using Nat.strong_induction_on with
    | h k prev =>
      intro G _ h
      by_cases z : k = 0
      · subst k
        rw [packs_iff G h.loop]
        exact Nat.zero_le _
      have pos := Nat.pos_of_ne_zero z
      obtain ⟨l,sz,_⟩ := complement h
      by_contra bad
      obtain ⟨low,extreme⟩ := extreme_of_bad ih size h sz pos bad prev
      apply bad
      apply (criterion h sz).mpr
      by_cases small : (core (edges G)).card ≤ k*l
      · omega
      suffices witness : ∃ P, Valid (core (edges G)) P ∧
          (core (edges G)).card ≤ k*l + 2 * P.card by
        obtain ⟨P,v,sizeP⟩ := witness
        exact sizeP.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (bound v)) _)
      have excess := lt_of_not_ge small
      rcases low.eq_or_lt with eq|lt
      · subst l
        refine mid V G k h.loop h.outdeg h.indeg pos sz ?_ excess
        intro D _ m hl ho hi same
        obtain ⟨a,b,c⟩ := extreme D m ⟨⟨hl,ho,hi⟩,same⟩
        exact ⟨a,b,fun e => c (Or.inl e)⟩
      · refine sparse V G k l h.loop h.outdeg h.indeg pos lt sz ?_ excess
        intro D _ m hl ho hi same
        exact extreme D m ⟨⟨hl,ho,hi⟩,same⟩

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R5

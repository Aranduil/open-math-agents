import OMAReductions.R_mo_251558_R3_H2_R1

-- Reduction mo-251558.R3.H2.R1.H2.R1
-- Credit: @Dirac-sea1
-- Source: https://mathoverflow.net/questions/251558 (Joao Costalonga)

/-!
# Compulsory positions and a unit-gain problem

This reduction of the ordered-cover step leaves two questions. Count
vertices throughout. Paths in the two questions use the labels as actual
vertices. The final compression records their origins in J and proves
all the witness requirements, including injectivity.

* H1 asks about positions common to all longest paths between the given
  ends. If they are independent on the displayed path, does every one of
  their path neighbors share a label with a common position? The test is
  restricted to covers with no smaller covered interval and two disjoint
  crossing jumps across every interior cut.
* H2 starts with a cover for which longer paths already exist. All wins
  gain exactly one and miss a specified ordinary edge ab. Can a path from
  the first end reach a or b without that edge and without shortening?
  The two sides have no covered subinterval and the cut has two disjoint
  crossing jumps. Only the ordinary edge is forbidden. The walk a,h,b
  through a label h remains legal.

We prove the conditional result even without the marking and escape
assumptions. The motivation for working on the unmarked cover is the
insertion argument in Dirac-sea1/math-solutions, MO251558, THEOREM.md §2.
There is no bound on the number of positions, labels or jumps.

Work at a least failing length, using the induction hypothesis for all
shorter covers. Thin only the current cover using @MonMothma1ABY's lemma.
Contracting a consecutive pair retains all row sizes since contact with
both would already give a win. Lift a shorter instance's winner by using
one or both representatives of the contracted position. Failure of a
strict gain forces a tie omitting one end of the pair. This proves
independence of the common positions.

To get the two-crossing test, a side covered except at one point needs a
path of at least its own size from its first end to that point. Induct on
the size of this side. When one label or one contact separates the pieces,
use smaller covers with an added terminal and shorter one-hole instances
to obtain two disjoint paths and a free joining label. The remaining case
is precisely where suppression of the hole invokes H2. Finally H1 and the
R3 closed-set lemma give the contradiction.

The relevant imports are the R3 closed-set proof (adapted there from
@bigdegenenergy), the path-edge correspondence, and the thinning lemma.
The present proof does not assume either open premise of the parent split.
-/

namespace OMA.R_mo_251558_R3_H2_R1_H2_R1

open Finset SimpleGraph
open OMA.R_mo_251558_R3_H2_R1.HubCore (consecutive thin)
open OMA.R_mo_251558_R3.SpineTally (closed_gain)

/-- Propagation from the intersection of longest paths. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : List V) (s t : V)
    (B : Finset V) (F : V → Finset V),
    let E := fun x y => (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail
    let R := fun x y => E x y ∨ (x ∈ B ∧ y ∈ F x) ∨ (y ∈ B ∧ x ∈ F y)
    let path := fun Q : List V =>
      Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧ Q.IsChain R
    let K := {x | x ∈ L ∧ ∀ Q, path Q → Q.length = L.length → x ∈ Q}
    let span := fun (A C : List V) h u v =>
      h ∈ B ∧ u ∈ A ∧ u ∈ F h ∧ v ∈ C ∧ v ∈ F h
    L.Nodup → L.head? = some s → L.getLast? = some t →
    (∀ x ∈ L, ∃ h ∈ B, x ∈ F h) →
    (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
    (∀ h ∈ B, ∃ x ∈ F h, ∀ g ∈ B, x ∈ F g → g = h) →
    (∀ h ∈ B, ∀ g ∈ B, h ≠ g → ∀ x ∈ F h, x ∈ F g → (F h).card = 3) →
    (∀ M : List V, M.IsInfix L → M ≠ [] → M.length < L.length →
      ∃ x ∈ M, ∀ h ∈ B, x ∈ F h → (F h ∩ M.toFinset).card ≤ 2) →
    (∀ A C : List V, L = A ++ C → 2 ≤ A.length → 2 ≤ C.length →
      ∃ h g u v p q, span A C h u v ∧ span A C g p q ∧ h ≠ g ∧ u ≠ p ∧ v ≠ q) →
    (∀ Q, path Q → Q.length ≤ L.length) →
    (∀ x ∈ K, ∀ y ∈ K, ¬E x y) →
    ∀ x ∈ K, ∀ y, E x y → ∃ h ∈ B, y ∈ F h ∧ ∃ z ∈ K, z ∈ F h

/-- Stability at an edge avoided by every unit-gain path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A C : List V) (s t a b : V)
    (B : Finset V) (F : V → Finset V),
    let L := A ++ C
    let E := fun x y => (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail
    let R := fun x y => E x y ∨ (x ∈ B ∧ y ∈ F x) ∨ (y ∈ B ∧ x ∈ F y)
    let path := fun Q : List V =>
      Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧ Q.IsChain R
    let keep := fun x y => ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)
    let span := fun h u v => h ∈ B ∧ u ∈ A ∧ u ∈ F h ∧ v ∈ C ∧ v ∈ F h
    L.Nodup → A.head? = some s → C.getLast? = some t →
    A.getLast? = some a → C.head? = some b →
    (∀ x ∈ L, ∃ h ∈ B, x ∈ F h) →
    (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
    (∃ h g u v p q, span h u v ∧ span g p q ∧ h ≠ g ∧ u ≠ p ∧ v ≠ q) →
    (∀ M : List V, M.IsInfix A ∨ M.IsInfix C → M ≠ [] →
      ∃ x ∈ M, ∀ h ∈ B, x ∈ F h → (F h ∩ M.toFinset).card ≤ 2) →
    (∃ Q, path Q ∧ Q.length = L.length + 1) →
    (∀ Q, path Q → L.length < Q.length → Q.length = L.length + 1 ∧ Q.IsChain keep) →
    ∃ W : List V, W.Nodup ∧ W.head? = some s ∧
      (W.getLast? = some a ∨ W.getLast? = some b) ∧
      W.IsChain (fun x y => R x y ∧ keep x y) ∧ L.length ≤ W.length

section Lists

variable {V : Type} [DecidableEq V]

/-! ## Lists and the return to marked transitions -/

omit [DecidableEq V] in
lemma pairs {L : List V} {x y : V} (h : (x,y) ∈ L.zip L.tail) :
    x ∈ L ∧ y ∈ L := by
  induction L with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      change (x,y) ∈ (a,b) :: (b :: l).zip l at h
      rcases List.mem_cons.mp h with e | m
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp
      obtain ⟨p,q⟩ := ih m
      exact ⟨List.mem_cons_of_mem _ p,List.mem_cons_of_mem _ q⟩

omit [DecidableEq V] in
lemma chain_edges {R : V → V → Prop} {L : List V} :
    L.IsChain R ↔ ∀ x y, (x,y) ∈ L.zip L.tail → R x y := by
  induction L with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons,ih]
      constructor
      · rintro ⟨e,s⟩ x y h
        change (x,y) ∈ (a,b) :: (b :: l).zip l at h
        rcases List.mem_cons.mp h with f|m
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
          exact e
        exact s x y m
      · intro s
        refine ⟨s a b (by simp), ?_⟩
        exact fun x y m => s x y (List.mem_cons_of_mem _ m)

omit [DecidableEq V] in
lemma spell {G : SimpleGraph V} {s t : V} (L : List V) (hl : L.IsChain G.Adj)
    (hs : L.head? = some s) (ht : L.getLast? = some t) :
    ∃ p : G.Walk s t, p.support = L := by
  induction L generalizing s with
  | nil => simp at hs
  | cons a l ih =>
    have eq : a = s := by simpa using hs
    subst a
    cases l with
    | nil =>
      have e : s = t := by simpa using ht
      subst s
      exact ⟨.nil,rfl⟩
    | cons b l =>
      obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp hl
      obtain ⟨p,e⟩ := ih rest rfl (by simpa only [List.getLast?_cons_cons] using ht)
      exact ⟨.cons step p, by rw [SimpleGraph.Walk.support_cons,e]⟩

set_option maxHeartbeats 1000000 in
/-- Read a path through actual label vertices as a path of marked transitions.
The carried containment of used labels gives freshness at each step. -/
lemma compress (L : List V) (B : Finset V) (F : V → Finset V)
    (out : ∀ h ∈ B, h ∉ L) (inside : ∀ h ∈ B, ∀ x ∈ F h, x ∈ L)
    (t : V) (et : t ∈ L) :
    let E := fun x y => (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail
    let R := fun x y => E x y ∨ (x ∈ B ∧ y ∈ F x) ∨ (y ∈ B ∧ x ∈ F y)
    ∀ (P : List V) (s : V), s ∈ L → P.head? = some s → P.getLast? = some t →
      P.Nodup → P.IsChain R →
      ∃ (W : List V) (J : Finset V) (f : V → V),
        W.Nodup ∧ W.head? = some s ∧ W.getLast? = some t ∧ (∀ x ∈ W, x ∈ L) ∧
        J ⊆ W.toFinset ∧ t ∉ J ∧ Set.InjOn f J ∧ (∀ x ∈ J, f x ∈ B) ∧
        W.IsChain (fun x y => if x ∈ J then x ∈ F (f x) ∧ y ∈ F (f x) else E x y) ∧
        W.length + J.card = P.length ∧ W ⊆ P ∧ ∀ x ∈ J, f x ∈ P := by
  intro E R P
  induction P using List.twoStepInduction with
  | nil => simp
  | singleton a =>
    intro s es hs ht _ _
    have e : a = s := by simpa using hs
    have d : a = t := by simpa using ht
    subst a
    subst s
    exact ⟨[t],∅,id,by simp [et]⟩
  | cons_cons a b l ihl ih =>
    intro s es hs ht nd ch
    have ea : a = s := by simpa using hs
    subst a
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨step, ch'⟩ := List.isChain_cons_cons.mp ch
    rw [List.getLast?_cons_cons] at ht
    rcases step with adj|⟨bad,_⟩|⟨bh,sb⟩
    · have eb : b ∈ L := adj.elim (fun h => (pairs h).2) (fun h => (pairs h).1)
      obtain ⟨W,J,f,wn,wh,wt,ws,jw,jt,inj,fb,cw,len,sub,use⟩ := ih b b eb rfl ht nd' ch'
      have sw : s ∉ W := fun m => fresh (sub m)
      have sj : s ∉ J := fun m => sw (List.mem_toFinset.mp (jw m))
      refine ⟨s::W,J,f,List.nodup_cons.mpr ⟨sw,wn⟩,rfl,?_,?_,?_,jt,inj,fb,?_,?_,?_,?_⟩
      · obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp wh
        exact (List.getLast?_cons_cons).trans wt
      · simpa only [List.forall_mem_cons] using And.intro es ws
      · exact fun x m => List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp (jw m)))
      · obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp wh
        exact List.isChain_cons_cons.mpr ⟨by simpa [sj] using adj,cw⟩
      · simp only [List.length_cons] at len ⊢
        omega
      · exact List.cons_subset_cons _ sub
      · exact fun x m => List.mem_cons_of_mem _ (use x m)
    · exact (out s bad es).elim
    · have bl := out b bh
      cases l with
      | nil =>
        have e : b = t := by simpa using ht
        exact (bl (e.symm ▸ et)).elim
      | cons c r =>
        obtain ⟨bc,cc⟩ := List.isChain_cons_cons.mp ch'
        have cb : c ∈ F b := by
          rcases bc with ab|⟨_,m⟩|⟨h,m⟩
          · exact (bl (ab.elim (fun d => (pairs d).1) (fun d => (pairs d).2))).elim
          · exact m
          · exact (bl (inside c h b m)).elim
        have ec := inside b bh c cb
        obtain ⟨nf,nd''⟩ := List.nodup_cons.mp nd'
        rw [List.getLast?_cons_cons] at ht
        obtain ⟨W,J,f,wn,wh,wt,ws,jw,jt,inj,fb,cw,len,sub,use⟩ := ihl c ec rfl ht nd'' cc
        have sw : s ∉ W := fun m => fresh (List.mem_cons_of_mem _ (sub m))
        have st : s ≠ t := fun e => sw (e.symm ▸ List.mem_of_getLast? wt)
        have sj : s ∉ J := fun m => sw (List.mem_toFinset.mp (jw m))
        let g := Function.update f s b
        have gs : g s = b := by simp [g]
        have other (x : V) (h : x ≠ s) : g x = f x := Function.update_of_ne h _ _
        have same (x : V) (m : x ∈ J) : g x = f x :=
          other x (fun e => sj (e ▸ m))
        refine ⟨s::W,insert s J,g,List.nodup_cons.mpr ⟨sw,wn⟩,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp wh
          exact List.getLast?_cons_cons.trans wt
        · simpa only [List.forall_mem_cons] using And.intro es ws
        · rw [List.toFinset_cons]
          exact Finset.insert_subset_insert s jw
        · simp [jt,Ne.symm st]
        · rw [coe_insert, Set.injOn_insert (show s ∉ (J : Set V) from sj)]
          refine ⟨?_,?_⟩
          · intro x hx y hy e
            rw [same x hx,same y hy] at e
            exact inj hx hy e
          · rintro ⟨x,hx,e⟩
            rw [gs,same x hx] at e
            exact nf (e ▸ use x hx)
        · intro x hx
          rcases mem_insert.mp hx with rfl|m
          · exact gs.symm ▸ bh
          · exact (same x m).symm ▸ fb x m
        · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp wh
          apply List.isChain_cons_cons.mpr
          refine ⟨by simp [gs,sb,cb],?_⟩
          apply chain_edges.mpr
          intro x y xy
          have xs : x ≠ s := fun e => sw (e ▸ (pairs xy).1)
          have p := chain_edges.mp cw x y xy
          simpa only [mem_insert,xs,false_or,other x xs] using p
        · rw [card_insert_of_notMem sj]
          simp only [List.length_cons] at len ⊢
          omega
        · exact List.cons_subset_cons _ (fun _ m => List.mem_cons_of_mem _ (sub m))
        · intro x hx
          rcases mem_insert.mp hx with rfl|m
          · rw [gs]
            simp
          · rw [same x m]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (use x m))

/-! ## Interval replacements and contraction -/

omit [DecidableEq V] in
/-- Lift a chain after contracting cliques. A vertex of the quotient is
expanded to one or two representatives to match incident edges and the
prescribed ends. No representative can recur in another fibre. -/
lemma lift_chain (R : V → V → Prop) (π : V → V)
    (clique : ∀ x y, x ≠ y → π x = π y → R x y)
    {s t : V} (W : List V) (wh : W.head? = some (π s)) (wt : W.getLast? = some (π t))
    (nd : W.Nodup) (walk : W.IsChain fun x y => ∃ a b, π a = x ∧ π b = y ∧ R a b) :
    ∃ Q : List V, Q.head? = some s ∧ Q.getLast? = some t ∧ Q.Nodup ∧
      Q.IsChain R ∧ W.Sublist (Q.map π) ∧ Q.map π ⊆ W := by
  induction W generalizing s with
  | nil => simp at wh
  | cons w l ih =>
    have e : w = π s := by simpa using wh
    subst w
    cases l with
    | nil =>
      have st : π s = π t := by simpa using wt
      by_cases h : s = t
      · subst s
        exact ⟨[t],by simp⟩
      refine ⟨[s,t],rfl,rfl,by simp [h],by simp [clique s t h st],?_,?_⟩
      · simp [st]
      · intro x hx
        simpa [st] using hx
    | cons y l =>
      obtain ⟨step,hc⟩ := List.isChain_cons_cons.mp walk
      obtain ⟨a,b,ea,eb,ab⟩ := step
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      obtain ⟨Q,qh,qt,qn,qc,sub,rng⟩ := ih (s := b) (by simp [eb])
        (List.getLast?_cons_cons.symm.trans wt) rest hc
      have new (v : V) (hv : π v = π s) : v ∉ Q :=
        fun m => fresh (hv ▸ rng (List.mem_map_of_mem m))
      have sn := new s rfl
      have an := new a ea
      obtain ⟨z,rfl⟩ := List.head?_eq_some_iff.mp qh
      by_cases same : s = a
      · subst a
        refine ⟨s::b::z,rfl,List.getLast?_cons_cons.trans qt,
          List.nodup_cons.mpr ⟨sn,qn⟩,List.isChain_cons_cons.mpr ⟨ab,qc⟩,?_,?_⟩
        · exact List.Sublist.cons_cons _ sub
        · exact List.cons_subset_cons _ rng
      · refine ⟨s::a::b::z,rfl,?_,?_,?_,?_,?_⟩
        · exact List.getLast?_cons_cons.trans (List.getLast?_cons_cons.trans qt)
        · exact List.nodup_cons.mpr ⟨by rw [List.mem_cons,not_or]; exact ⟨same,sn⟩,
            List.nodup_cons.mpr ⟨an,qn⟩⟩
        · exact List.isChain_cons_cons.mpr
            ⟨clique s a same ea.symm,List.isChain_cons_cons.mpr ⟨ab,qc⟩⟩
        · exact List.Sublist.cons_cons _ (List.Sublist.cons _ sub)
        · intro x m
          rw [List.map_cons,List.map_cons] at m
          rcases List.mem_cons.mp m with rfl|m
          · exact List.mem_cons_self
          rcases List.mem_cons.mp m with rfl|m
          · simp [ea]
          exact List.mem_cons_of_mem _ (rng m)

omit [DecidableEq V] in
lemma unzip {L : List V} {x y : V} :
    (x,y) ∈ L.zip L.tail ↔ ∃ A D, L = A ++ x :: y :: D := by
  induction L with
  | nil => simp
  | cons a l ih =>
    constructor
    · intro h
      cases l with
      | nil => simp at h
      | cons b t =>
        change (x,y) ∈ (a,b) :: (b :: t).zip t at h
        rcases List.mem_cons.mp h with e|m
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
          exact ⟨[],t,rfl⟩
        obtain ⟨A,D,e⟩ := ih.mp m
        exact ⟨a::A,D,by simp only [List.cons_append, ← e]⟩
    · rintro ⟨A,D,e⟩
      cases A with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact List.mem_cons_self
      | cons b A =>
        obtain ⟨_,eq⟩ := List.cons.inj e
        have m := ih.mpr ⟨A,D,eq⟩
        cases l with
        | nil => simp at m
        | cons c t =>
          exact List.mem_cons_of_mem _ m

omit [DecidableEq V] in
lemma pairs_mono {M L : List V} (e : M.IsInfix L) {x y : V}
    (h : (x,y) ∈ M.zip M.tail) : (x,y) ∈ L.zip L.tail := by
  obtain ⟨A,D,rfl⟩ := e
  obtain ⟨U,W,rfl⟩ := unzip.mp h
  exact unzip.mpr ⟨A ++ U, W ++ D, by simp⟩

omit [DecidableEq V] in
lemma infix_chain {M L : List V} (e : M.IsInfix L) {R : V → V → Prop}
    (h : L.IsChain R) : M.IsChain R :=
  chain_edges.mpr fun x y step => chain_edges.mp h x y (pairs_mono e step)

omit [DecidableEq V] in
lemma no_twin {L : List V} (n : L.Nodup) (x : V) (h : (x,x) ∈ L.zip L.tail) : False := by
  obtain ⟨A,D,rfl⟩ := unzip.mp h
  have e := n.of_append_right
  exact e.notMem List.mem_cons_self

omit [DecidableEq V] in
lemma extend_block {R : V → V → Prop} {A D U W : List V} {s t : V}
    (nd : (A ++ U ++ D).Nodup) (chain : (A ++ U ++ D).IsChain R)
    (u0 : U.head? = some s) (u1 : U.getLast? = some t)
    (w0 : W.head? = some s) (w1 : W.getLast? = some t)
    (wn : W.Nodup) (wc : W.IsChain R)
    (extra : ∀ x ∈ W, x ∉ U → x ∉ A ∧ x ∉ D) :
    (A ++ W ++ D).head? = (A ++ U ++ D).head? ∧
    (A ++ W ++ D).getLast? = (A ++ U ++ D).getLast? ∧
    (A ++ W ++ D).Nodup ∧ (A ++ W ++ D).IsChain R := by
  obtain ⟨au,d,ad⟩ := List.nodup_append.mp nd
  obtain ⟨a,_,away⟩ := List.nodup_append.mp au
  obtain ⟨cu,cd,last⟩ := List.isChain_append.mp chain
  obtain ⟨ca,_,first⟩ := List.isChain_append.mp cu
  refine ⟨by simp only [List.head?_append,w0,u0],by simp only [List.getLast?_append,w1,u1],
    List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨a,wn,?_⟩,d,?_⟩,?_⟩
  · intro x hx y hy e
    subst y
    exact (extra x hy (fun m => away x hx x m rfl)).1 hx
  · intro x hx y hy e
    subst y
    rcases List.mem_append.mp hx with k|k
    · exact ad x (List.mem_append_left _ k) x hy rfl
    exact (extra x k (fun m => ad x (List.mem_append_right _ m) x hy rfl)).2 hy
  · simp only [List.isChain_append,List.getLast?_append,w0,w1]
    simp only [List.getLast?_append,u1] at last
    rw [u0] at first
    exact ⟨⟨ca,wc,first⟩,cd,last⟩

omit [DecidableEq V] in
lemma all_mem {R : V → V → Prop} {P : V → Prop} (step : ∀ x y, R x y → P y)
    {L : List V} (c : L.IsChain R) {s : V} (h : L.head? = some s) (m : P s) :
    ∀ x ∈ L, P x := by
  induction L generalizing s with
  | nil => simp
  | cons a l ih =>
    have e : a = s := by simpa using h
    subst a
    rw [List.forall_mem_cons]
    refine ⟨m,?_⟩
    cases l with
    | nil => simp
    | cons b l =>
      obtain ⟨edge,next⟩ := List.isChain_cons_cons.mp c
      exact ih next rfl (step _ _ edge)

lemma path_mem {M Q : List V} {A : Finset V} {D : V → Finset V}
    (sub : ∀ h ∈ A, D h ⊆ M.toFinset)
    (head : Q.head? = M.head?)
    (walk : Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
      (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y))) :
    ∀ x ∈ Q, x ∈ M ∨ x ∈ A := by
  cases e : Q.head? with
  | none =>
    rw [List.head?_eq_none_iff.mp e]
    simp
  | some s =>
    refine all_mem ?_ walk e (Or.inl (List.mem_of_head? (head.symm.trans e)))
    intro x y h
    rcases h with a|⟨m,f⟩|⟨m,_⟩
    · exact Or.inl (a.elim (fun z => (pairs z).2) (fun z => (pairs z).1))
    · exact Or.inl (List.mem_toFinset.mp (sub _ m f))
    · exact Or.inr m

lemma smaller {n : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {M : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    (lt : M.length < n) (nd : M.Nodup) (ms : M.head? = some s) (mt : M.getLast? = some t)
    (cov : ∀ x ∈ M, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ M ∧ 3 ≤ (F h).card ∧ F h ⊆ M.toFinset)
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x) (mc : M.IsChain R)
    (link : ∀ h ∈ B, ∀ x ∈ F h, R x h) :
    ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ M ∨ x ∈ B) ∧ M.length < Q.length := by
  obtain ⟨Q,qn,qs,qt,qc,ql⟩ := short M s t B F lt nd ms mt cov size
  refine ⟨Q,qn,qs,qt,?_,path_mem (fun h m => (size h m).2.2) (qs.trans ms.symm) qc,ql⟩
  apply qc.imp
  rintro x y (e|⟨m,f⟩|⟨m,f⟩)
  · exact e.elim (fun p => chain_edges.mp mc x y p) (fun p => sym y x (chain_edges.mp mc y x p))
  · exact sym y x (link x m y f)
  · exact link y m x f

omit [DecidableEq V] in
lemma bound_part {L U : List V} {B : Finset V} {R : V → V → Prop}
    (nd : L.Nodup) (sp : L.IsChain R) (out : ∀ h ∈ B, h ∉ L)
    (bound : ∀ Q : List V, Q.Nodup → Q.head? = L.head? → Q.getLast? = L.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ L ∨ x ∈ B) → Q.length ≤ L.length) (part : U.IsInfix L) :
    ∀ Q : List V, Q.Nodup → Q.head? = U.head? → Q.getLast? = U.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ U ∨ x ∈ B) → Q.length ≤ U.length := by
  intro Q qn qs qt qc mem
  by_cases empty : U = []
  · have z := List.head?_eq_none_iff.mp (qs.trans (by simp [empty]))
    simp [z]
  obtain ⟨A,D,rfl⟩ := part
  have extra (x : V) (m : x ∈ Q) (a : x ∉ U) : x ∉ A ∧ x ∉ D := by
    have k := out x ((mem x m).resolve_left a)
    simp only [List.mem_append,not_or] at k
    exact ⟨k.1.1,k.2⟩
  have u0 := List.head?_eq_some_head empty
  have u1 := List.getLast?_eq_some_getLast empty
  obtain ⟨h,t,w,c⟩ := extend_block nd sp u0 u1 (qs.trans u0) (qt.trans u1) qn qc extra
  have b := bound _ w h t c (by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with (m|m)|m
    · exact Or.inl (Or.inl (Or.inl m))
    · exact (mem x m).imp_left (fun u => Or.inl (Or.inr u))
    · exact Or.inl (Or.inr m))
  simp only [List.length_append] at b
  omega

omit [DecidableEq V] in
lemma bound_reverse {L : List V} {B : Finset V} {R : V → V → Prop}
    (sym : ∀ x y, R x y → R y x) (bound : ∀ Q : List V, Q.Nodup → Q.head? = L.head? → Q.getLast? = L.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ L ∨ x ∈ B) → Q.length ≤ L.length) :
    ∀ Q : List V, Q.Nodup → Q.head? = L.reverse.head? → Q.getLast? = L.reverse.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ L.reverse ∨ x ∈ B) → Q.length ≤ L.reverse.length := by
  intro Q qn qs qt qc mem
  rw [List.head?_reverse] at qs
  rw [List.getLast?_reverse] at qt
  have b := bound Q.reverse (List.nodup_reverse.mpr qn)
    (List.head?_reverse.trans qt) (List.getLast?_reverse.trans qs)
    (List.isChain_reverse.mpr (qc.imp (fun _ _ h => sym _ _ h))) (by simpa using mem)
  simpa using b

lemma exposed {n : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {M : List V} {B : Finset V} {F : V → Finset V}
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    (lt : M.length < n) (nd : M.Nodup) (sp : M.IsChain R)
    (out : ∀ h ∈ B, h ∉ M) (link : ∀ h ∈ B, ∀ x ∈ F h, R x h)
    (bound : ∀ Q : List V, Q.Nodup → Q.head? = M.head? → Q.getLast? = M.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ M ∨ x ∈ B) → Q.length ≤ M.length) (ne : M ≠ []) :
    ∃ x ∈ M, ∀ h ∈ B, x ∈ F h → (F h ∩ M.toFinset).card ≤ 2 := by
  by_contra! bad
  let D := fun h => F h ∩ M.toFinset
  let A := B.filter fun h => 3 ≤ (D h).card
  have sub : A ⊆ B := filter_subset _ _
  have cv : ∀ x ∈ M, ∃ h ∈ A, x ∈ D h := by
    intro x m
    obtain ⟨h,b,f,k⟩ := bad x m
    exact ⟨h,mem_filter.mpr ⟨b,k⟩,mem_inter.mpr ⟨f,List.mem_toFinset.mpr m⟩⟩
  have sz : ∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset :=
    fun h a => ⟨out h (sub a),(mem_filter.mp a).2,inter_subset_right⟩
  have head := List.head?_eq_some_head ne
  have last := List.getLast?_eq_some_getLast ne
  obtain ⟨Q,qn,qs,qt,qc,mem,long⟩ := smaller short lt nd head last cv sz sym sp
    (fun h a x f => link h (sub a) x (mem_inter.mp f).1)
  exact long.not_ge (bound _ qn (qs.trans head.symm) (qt.trans last.symm) qc
    (fun x m => (mem x m).imp_right (fun a => sub a)))

omit [DecidableEq V] in
lemma no_insert {L : List V} {B : Finset V} {F : V → Finset V}
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    (nd : L.Nodup) (sp : L.IsChain R)
    (out : ∀ h ∈ B, h ∉ L) (link : ∀ h ∈ B, ∀ x ∈ F h, R x h)
    (bound : ∀ Q : List V, Q.Nodup → Q.head? = L.head? → Q.getLast? = L.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ L ∨ x ∈ B) → Q.length ≤ L.length)
    {a b h : V} (ab : (a,b) ∈ L.zip L.tail) (bh : h ∈ B)
    (ah : a ∈ F h) (zh : b ∈ F h) : False := by
  obtain ⟨A,D,rfl⟩ := unzip.mp ab
  have h0 := out h bh
  simp only [List.mem_append,List.mem_cons,not_or] at h0
  have an : a ≠ h := Ne.symm h0.2.1
  have bn : h ≠ b := h0.2.2.1
  have ne : a ≠ b := fun e => by subst b; exact no_twin nd _ ab
  have nd' : (A ++ [a,b] ++ D).Nodup := by simpa using nd
  have sp' : (A ++ [a,b] ++ D).IsChain R := by simpa using sp
  have wn : [a,h,b].Nodup := by simp [an,bn,ne]
  have wc : [a,h,b].IsChain R := by simp [link h bh a ah,sym b h (link h bh b zh)]
  obtain ⟨_,_,qn,qc⟩ := extend_block (s:=a) (t:=b) nd' sp' rfl rfl rfl rfl wn wc (by
    intro x m k
    simp at m k
    obtain rfl : x = h := by tauto
    exact ⟨h0.1,h0.2.2.2⟩)
  have bd := bound _ qn (by simp) (by simp) qc (by
    intro x m
    simp at m ⊢
    rcases m with m|rfl|rfl|rfl|m <;> tauto)
  simp at bd

omit [DecidableEq V] in
lemma collapse_one {L : List V} {R S : V → V → Prop} {a b : V}
    (nd : L.Nodup) (ab : (a,b) ∈ L.zip L.tail) (walk : L.IsChain R)
    (π : V → V) (eq : π b = a) (fix : ∀ y, y ≠ b → π y = y)
    (map : ∀ x y, R x y → S (π x) (π y)) :
    ∃ M : List V, M.Nodup ∧ M.head? = L.head?.map π ∧ M.getLast? = L.getLast?.map π ∧
      M.IsChain S ∧ M.length + 1 = L.length ∧ ∀ x, x ∈ M ↔ ∃ y ∈ L, π y = x := by
  have ne : a ≠ b := fun e => by subst b; exact no_twin nd _ ab
  obtain ⟨A,D,rfl⟩ := unzip.mp ab
  have mx (U : List V) (h : U.IsChain R) : (U.map π).IsChain S := by
    induction U with
    | nil => simp
    | cons x l ih =>
      cases l with
      | nil => simp
      | cons y l =>
        obtain ⟨p,q⟩ := List.isChain_cons_cons.mp h
        exact List.isChain_cons_cons.mpr ⟨map _ _ p, ih q⟩
  have mc := mx _ walk
  have anf : b ∉ A := fun m => (List.nodup_append.mp nd).2.2 b m b (by simp) rfl
  have dnf : b ∉ D := (nd.of_append_right.tail).notMem
  have unchanged {Q : List V} (n : b ∉ Q) : Q.map π = Q := by
    conv_rhs => rw [← List.map_id Q]
    exact List.map_eq_map_iff.mpr (fun x m => fix x (fun e => n (e ▸ m)))
  have ma : (A ++ a::b::D).map π = A ++ a::a::D := by
    simp only [List.map_append,List.map_cons,eq,fix a ne,unchanged anf,unchanged dnf]
  rw [ma] at mc
  refine ⟨A ++ a::D,?_,?_,?_,?_,by simp [Nat.add_assoc],?_⟩
  · obtain ⟨an,rn,dis⟩ := List.nodup_append.mp nd
    rw [List.nodup_cons,List.nodup_cons] at rn
    refine List.nodup_append.mpr ⟨an,List.nodup_cons.mpr ⟨?_,rn.2.2⟩,?_⟩
    · exact fun m => rn.1 (List.mem_cons_of_mem _ m)
    · intro x m y u
      exact dis x m y (by simp only [List.mem_cons] at u ⊢; tauto)
  · rw [← List.head?_map,ma]
    simp only [List.head?_append,List.head?_cons]
  · rw [← List.getLast?_map,ma]
    simp only [List.getLast?_append,List.getLast?_cons_cons]
  · simp only [List.isChain_append,List.isChain_cons_cons,List.head?_cons] at mc ⊢
    exact ⟨mc.1,mc.2.1.2,mc.2.2⟩
  · intro x
    rw [← List.mem_map, ma]
    simp

set_option maxHeartbeats 1200000 in
/-- No two consecutive positions are indispensable in a minimal obstruction.
The contracted position may carry labels from both of its preimages. -/
lemma flex_edge {n : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    (ln : L.length = n) (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (sp : L.IsChain R) (cov : ∀ x ∈ L, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset)
    (link : ∀ h ∈ B, ∀ x ∈ F h, R x h)
    (best : ∀ Q : List V, Q.Nodup → Q.head? = some s → Q.getLast? = some t →
      Q.IsChain R → Q.length ≤ L.length)
    {a b : V} (ab : (a,b) ∈ L.zip L.tail) :
    ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧ Q.IsChain R ∧
      Q.length = L.length ∧ (a ∉ Q ∨ b ∉ Q) := by
  have out : ∀ h ∈ B, h ∉ L := fun h m => (size h m).1
  have ban {h : V} (m : h ∈ B) (f : a ∈ F h) (g : b ∈ F h) : False :=
    no_insert sym nd sp out link
      (fun Q d a' b' c _ => best Q d (a'.trans ls) (b'.trans lt) c) ab m f g
  have ne : a ≠ b := fun e => by subst b; exact no_twin nd _ ab
  let π : V → V := fun x => if x = b then a else x
  have eq : π b = a := if_pos rfl
  have fix (x : V) (e : x ≠ b) : π x = x := if_neg e
  have fixed (h : V) (m : h ∈ B) : π h = h :=
    fix _ fun e => out h m (e.symm ▸ (pairs ab).2)
  have one (x y : V) (h : π x = π y) : x = y ∨ x = a ∧ y = b ∨ x = b ∧ y = a := by
    unfold π at h
    split_ifs at h <;> grind
  have cl : ∀ x y, x ≠ y → π x = π y → R x y := by
    intro x y d e
    have r := chain_edges.mp sp a b ab
    rcases (one x y e).resolve_left d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact r
    · exact sym _ _ r
  let S := fun x y => ∃ u v, π u = x ∧ π v = y ∧ R u v
  have sy : ∀ x y, S x y → S y x := by
    rintro x y ⟨u,v,d,e,r⟩
    exact ⟨v,u,e,d,sym _ _ r⟩
  obtain ⟨M,mn,ms,mt,mc,ml,mr⟩ := collapse_one nd ab sp π eq fix
    (S := S) (fun x y h => ⟨x,y,rfl,rfl,h⟩)
  let D := fun h => (F h).image π
  have cv : ∀ x ∈ M, ∃ h ∈ B, x ∈ D h := by
    intro x m
    obtain ⟨y,p,rfl⟩ := (mr x).mp m
    obtain ⟨h,k,j⟩ := cov y p
    exact ⟨h,k,mem_image_of_mem π j⟩
  have sz : ∀ h ∈ B, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset := by
    intro h m
    refine ⟨?_,?_,?_⟩
    · intro hyp
      obtain ⟨x,p,e⟩ := (mr h).mp hyp
      by_cases g : x = b
      · rw [g,eq] at e
        exact out h m (e ▸ (pairs ab).1)
      rw [fix _ g] at e
      exact out h m (e ▸ p)
    · have e : Set.InjOn π (F h) := by
        intro x p y q f
        rcases one x y f with r|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact r
        · exact (ban m p q).elim
        · exact (ban m q p).elim
      unfold D
      rw [card_image_iff.mpr e]
      exact (size h m).2.1
    · intro x p
      obtain ⟨y,k,rfl⟩ := mem_image.mp p
      exact List.mem_toFinset.mpr ((mr _).mpr
        ⟨y,List.mem_toFinset.mp ((size h m).2.2 k),rfl⟩)
  have lk : ∀ h ∈ B, ∀ x ∈ D h, S x h := by
    intro h m x g
    obtain ⟨y,p,rfl⟩ := mem_image.mp g
    exact ⟨y,h,rfl,fixed h m,link h m y p⟩
  rw [ls] at ms
  rw [lt] at mt
  obtain ⟨W,wn,wh,wt,wc,_,long⟩ := smaller short (by omega : M.length < n) mn
    (show M.head? = some (π s) from ms) (show M.getLast? = some (π t) from mt) cv sz sy mc lk
  obtain ⟨Q,qh,qt,qn,qc,sub,_⟩ := lift_chain R π cl W wh wt wn wc
  have bound := best Q qn qh qt qc
  have h := sub.length_le
  rw [List.length_map] at h
  refine ⟨Q,qn,qh,qt,qc,by omega,?_⟩
  have ef : W = Q.map π := sub.eq_of_length (by rw [List.length_map]; omega)
  rw [ef] at wn
  by_contra! both
  exact ne (List.inj_on_of_nodup_map wn both.1 both.2 ((fix _ ne).trans eq.symm))

/-! ## Paths from the two sides of a cut -/

omit [DecidableEq V] in
lemma snoc {R : V → V → Prop} {L : List V} {s z : V}
    (nd : L.Nodup) (sh : L.head? = some s) (tz : L.getLast? = some z)
    (wc : L.IsChain R) (lt : 1 < L.length) :
    ∃ (U : List V) (x : V), L = U ++ [z] ∧ U.Nodup ∧ U.head? = some s ∧
      U.getLast? = some x ∧ U.IsChain R ∧ z ∉ U ∧ R x z := by
  obtain ⟨U,rfl⟩ := List.getLast?_eq_some_iff.mp tz
  have ne : U ≠ [] := fun e => by simp [e] at lt
  obtain ⟨un,_,dis⟩ := List.nodup_append.mp nd
  obtain ⟨uc,_,b⟩ := List.isChain_append.mp wc
  have endU := List.getLast?_eq_some_getLast ne
  rw [List.head?_append_of_ne_nil _ ne] at sh
  exact ⟨U,_,rfl,un,sh,endU,uc,fun m => dis z m z (by simp) rfl,b _ endU _ rfl⟩

omit [DecidableEq V] in
lemma pair_snoc {M : List V} {x y z : V} :
    (x,y) ∈ (M ++ [z]).zip (M ++ [z]).tail →
    (x,y) ∈ M.zip M.tail ∨ (M.getLast? = some x ∧ y = z) := by
  refine (chain_edges (L := M ++ [z]) (R := fun a b =>
    (a,b) ∈ M.zip M.tail ∨ M.getLast? = some a ∧ b = z)).mp ?_ x y
  refine List.isChain_append.mpr ⟨chain_edges.mpr (fun _ _ p => Or.inl p),by simp,?_⟩
  intro a ha b hb
  exact Or.inr ⟨ha,(Option.some.inj hb).symm⟩

omit [DecidableEq V] in
lemma concat_one {R : V → V → Prop} {Q : List V} {u v h : V}
    (nd : Q.Nodup) (qs : Q.head? = some u) (qe : Q.getLast? = some v)
    (qc : Q.IsChain R) (fresh : h ∉ Q) (e : R v h) :
    (Q ++ [h]).Nodup ∧ (Q ++ [h]).head? = some u ∧
      (Q ++ [h]).getLast? = some h ∧ (Q ++ [h]).IsChain R := by
  refine ⟨List.nodup_append.mpr ⟨nd,by simp,?_⟩,
    by rw [List.head?_append,qs]; rfl,List.getLast?_concat,?_⟩
  · intro x m y k eq
    obtain rfl : y = h := by simpa using k
    exact fresh (eq ▸ m)
  · refine List.isChain_append.mpr ⟨qc,by simp,?_⟩
    simp [qe,e]

set_option maxHeartbeats 1000000 in
/-- A terminal appended on one side can only be reached via a label
when there is no improvement confined to that side. -/
lemma drop_terminal {n : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {A : List V} {u z : V} {I B : Finset V} {D : V → Finset V}
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    (sub : I ⊆ B) (ah : A.head? = some u) (an : A.Nodup) (ac : A.IsChain R)
    (fresh : z ∉ A) (lt : A.length + 1 < n)
    (cov : ∀ x ∈ A ++ [z], ∃ h ∈ I, x ∈ D h)
    (size : ∀ h ∈ I, h ∉ A ++ [z] ∧ 3 ≤ (D h).card ∧ D h ⊆ (A ++ [z]).toFinset)
    (link : ∀ h ∈ I, ∀ x ∈ D h, x ≠ z → R x h)
    (bound : ∀ Q : List V, Q.Nodup → Q.head? = A.head? → Q.getLast? = A.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ A ∨ x ∈ B) → Q.length ≤ A.length) :
    ∃ h ∈ I, z ∈ D h ∧ ∃ p ∈ A, p ∈ D h ∧
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some u ∧ Q.getLast? = some p ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ A ∨ (x ∈ I ∧ x ≠ h)) ∧ A.length ≤ Q.length := by
  let M := A ++ [z]
  let J := (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
    (x ∈ I ∧ y ∈ D x) ∨ (y ∈ I ∧ x ∈ D y))
  have zI : z ∉ I := fun m => (size z m).1 (by simp)
  have ms : M.head? = some u := by unfold M; rw [List.head?_append,ah]; rfl
  have mn : M.Nodup := List.nodup_append.mpr ⟨an,by simp,by
    intro x m y k e
    obtain rfl : y = z := by simpa using k
    exact fresh (e ▸ m)⟩
  have ml : M.length = A.length + 1 := by simp [M]
  obtain ⟨W,wn,wh,wt,wc,wl⟩ :=
    short M u z I D (ml ▸ lt) mn ms List.getLast?_concat cov size
  have len : 1 ≤ A.length := by obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp ah; simp
  have wm := path_mem (fun h m => (size h m).2.2) (wh.trans ms.symm) wc
  obtain ⟨P,h,e,pn,ph,pt,pc,pz,hz⟩ := snoc wn wh wt wc (by omega)
  have pm (x : V) (m : x ∈ P) : x ∈ A ∨ x ∈ I := by
    have k := wm x (e.symm ▸ List.mem_append_left [z] m)
    have nz : x ≠ z := fun eq => pz (eq ▸ m)
    simpa [nz] using k
  have pl : A.length < P.length := by rw [e,List.length_append] at wl; simp at wl; exact wl
  have hz' : h ≠ z := fun d => pz (d ▸ List.mem_of_getLast? pt)
  have back {x y : V} (m : J x y) (x0 : x ≠ z) (y0 : y ≠ z) : R x y := by
    have pa {a b : V} (step : (a,b) ∈ M.zip M.tail) (nz : b ≠ z) : R a b :=
      chain_edges.mp ac a b ((pair_snoc step).resolve_right (fun s => nz s.2))
    rcases m with (f|f)|⟨k,g⟩|⟨k,g⟩
    · exact pa f y0
    · exact sym y x (pa f x0)
    · exact sym y x (link x k y g y0)
    · exact link y k x g x0
  have pr : P.IsChain R := by
    refine chain_edges.mpr fun x y m => back (chain_edges.mp pc x y m) ?_ ?_
    · exact fun d => pz (d ▸ (pairs m).1)
    · exact fun d => pz (d ▸ (pairs m).2)
  have exit : h ∈ I ∧ z ∈ D h := by
    rcases hz with (f|f)|g|g
    · rcases pair_snoc f with a|a
      · exact (fresh (pairs a).2).elim
      exact (pl.not_ge (bound _ pn (ph.trans ah.symm) (pt.trans a.1.symm) pr
        (fun x m => (pm x m).imp_right fun i => sub i))).elim
    · rcases pair_snoc f with a|a
      · exact (fresh (pairs a).1).elim
      exact (hz' a.2).elim
    · exact g
    · exact (zI g.1).elim
  have hM := (size h exit.1).1
  obtain ⟨Q,p,d,qn,qh,qt,qc,qf,pj⟩ := snoc pn ph pt pc (by omega)
  have pd : p ∈ D h := by
    rcases pj with (f|f)|⟨i,k⟩|⟨_,k⟩
    · exact (hM (pairs f).2).elim
    · exact (hM (pairs f).1).elim
    · exact (hM (List.mem_toFinset.mp ((size p i).2.2 k))).elim
    · exact k
  have qm (x : V) (m : x ∈ Q) : x ∈ P := d.symm ▸ List.mem_append_left [h] m
  have pa : p ∈ A := by
    have mem := List.mem_toFinset.mp ((size h exit.1).2.2 pd)
    have pe : p ≠ z := fun g => pz (g ▸ qm _ (List.mem_of_getLast? qt))
    simpa [pe] using mem
  refine ⟨h,exit.1,exit.2,p,pa,pd,Q,qn,qh,qt,(List.isChain_append.mp (d ▸ pr)).1,?_,?_⟩
  · intro x m
    exact (pm _ (qm _ m)).imp_right fun i => ⟨i,fun w => qf (w ▸ m)⟩
  · rw [d,List.length_append,List.length_singleton] at pl
    omega

set_option maxHeartbeats 900000 in
/-- If all crossing labels have two contacts on this side, sharing a single
new terminal among them yields a path out via one free crossing label. -/
lemma rich_arm {n : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {A C : List V} {s : V} {B : Finset V} {F : V → Finset V}
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    (nd : (A ++ C).Nodup) (ah : A.head? = some s) (ac : A.IsChain R)
    (cov : ∀ x ∈ A ++ C, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ A ++ C ∧ 3 ≤ (F h).card ∧ F h ⊆ (A ++ C).toFinset)
    (link : ∀ h ∈ B, ∀ x ∈ F h, R x h)
    (ab : ∀ Q : List V, Q.Nodup → Q.head? = A.head? → Q.getLast? = A.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ A ∨ x ∈ B) → Q.length ≤ A.length)
    (len : A.length + 1 < n)
    (cross : ∃ h ∈ B, (∃ x ∈ A, x ∈ F h) ∧ (∃ v ∈ C, v ∈ F h))
    (big : ∀ h ∈ B, (∃ x ∈ A, x ∈ F h) → (∃ x ∈ C, x ∈ F h) →
      2 ≤ (F h ∩ A.toFinset).card) :
    ∃ h ∈ B, (∃ v ∈ C, v ∈ F h) ∧ ∃ u ∈ A, u ∈ F h ∧
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some u ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ A ∨ (x ∈ B ∧ x ≠ h ∧ ∃ y ∈ A, y ∈ F x)) ∧
      A.length ≤ Q.length := by
  classical
  obtain ⟨k,kb,ka,z,zc,zk⟩ := cross
  obtain ⟨an,_,dis⟩ := List.nodup_append.mp nd
  have za : z ∉ A := fun m => dis z m z zc rfl
  let I := B.filter fun h => ∃ x ∈ A, x ∈ F h
  let D := fun h => if ∃ y ∈ C, y ∈ F h then insert z (F h ∩ A.toFinset) else F h
  have sub : I ⊆ B := filter_subset _ _
  have cv : ∀ x ∈ A ++ [z], ∃ h ∈ I, x ∈ D h := by
    intro x m
    rcases List.mem_append.mp m with a|e
    · obtain ⟨h,hb,f⟩ := cov x (List.mem_append_left _ a)
      refine ⟨h,mem_filter.mpr ⟨hb,x,a,f⟩,?_⟩
      unfold D
      split
      · exact mem_insert_of_mem (mem_inter.mpr ⟨f,List.mem_toFinset.mpr a⟩)
      · exact f
    · have xz : x = z := by simpa using e
      subst x
      exact ⟨k,mem_filter.mpr ⟨kb,ka⟩,by
        unfold D
        rw [if_pos (show ∃ y ∈ C, y ∈ F k from ⟨z,zc,zk⟩)]
        exact mem_insert_self _ _⟩
  have sz : ∀ h ∈ I, h ∉ A ++ [z] ∧ 3 ≤ (D h).card ∧ D h ⊆ (A ++ [z]).toFinset := by
    intro h i
    obtain ⟨out,hz,hs⟩ := size h (sub i)
    refine ⟨?_,?_⟩
    · intro m
      rcases List.mem_append.mp m with a|e
      · exact out (List.mem_append_left _ a)
      obtain rfl : h = z := by simpa using e
      exact out (List.mem_append_right _ zc)
    unfold D
    split
    next hit =>
      have nz : z ∉ F h ∩ A.toFinset := fun m => za (List.mem_toFinset.mp (mem_inter.mp m).2)
      rw [card_insert_of_notMem nz]
      refine ⟨Nat.succ_le_succ (big h (sub i) (mem_filter.mp i).2 hit),?_⟩
      intro x m
      rcases mem_insert.mp m with rfl|r
      · simp
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (mem_inter.mp r).2))
    next miss =>
      refine ⟨hz,?_⟩
      intro x m
      have a := (List.mem_append.mp (List.mem_toFinset.mp (hs m))).resolve_right
        (fun c => miss ⟨x,c,m⟩)
      exact List.mem_toFinset.mpr (List.mem_append_left _ a)
  have orig (h : V) (x : V) (m : x ∈ D h) (ne : x ≠ z) : x ∈ F h := by
    unfold D at m
    split at m
    · exact (mem_inter.mp ((mem_insert.mp m).resolve_left ne)).1
    · exact m
  obtain ⟨h,i,f,u,ua,uh,Q,qn,qs,qt,qc,qm,ql⟩ :=
    drop_terminal short sym sub ah an ac za len cv sz
      (fun h i x m ne => link h (sub i) x (orig h x m ne)) ab
  have hit : ∃ v ∈ C, v ∈ F h := by
    by_contra e
    unfold D at f
    rw [if_neg e] at f
    exact e ⟨z,zc,f⟩
  refine ⟨h,sub i,hit,u,ua,orig h u uh (fun e => za (e ▸ ua)),Q,qn,qs,qt,qc,?_,ql⟩
  intro x m
  rcases qm x m with l|⟨i,d⟩
  · exact Or.inl l
  obtain ⟨p,q⟩ := mem_filter.mp i
  exact Or.inr ⟨p,d,q⟩

lemma one_arm {k : ℕ} {R : V → V → Prop} (reach : ∀ (M : List V) (u p : V) (I : Finset V) (D : V → Finset V),
      M.length < k → M.Nodup → M.head? = some u → p ∈ M → M.IsChain R →
      (∀ x ∈ M, x ≠ p → ∃ h ∈ I, x ∈ D h) →
      (∀ h ∈ I, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      (∀ h ∈ I, ∀ x ∈ D h, R x h) →
      (∀ Q : List V, Q.Nodup → Q.head? = M.head? → Q.getLast? = M.getLast? →
        Q.IsChain R → (∀ x ∈ Q, x ∈ M ∨ x ∈ I) → Q.length ≤ M.length) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some u ∧ Q.getLast? = some p ∧
        Q.IsChain R ∧ (∀ x ∈ Q, x ∈ M ∨ x ∈ I) ∧ M.length ≤ Q.length)
    {A C : List V} {s p : V} {B : Finset V} {F : V → Finset V}
    (nd : (A ++ C).Nodup) (ah : A.head? = some s) (ac : A.IsChain R)
    (cov : ∀ x ∈ A ++ C, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ A ++ C ∧ 3 ≤ (F h).card ∧ F h ⊆ (A ++ C).toFinset)
    (link : ∀ h ∈ B, ∀ x ∈ F h, R x h) (ab : ∀ Q : List V, Q.Nodup → Q.head? = A.head? → Q.getLast? = A.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ A ∨ x ∈ B) → Q.length ≤ A.length)
    (len : A.length < k) (pa : p ∈ A)
    (single : ∀ h ∈ B, ∀ u ∈ A, u ∈ F h → (∃ v ∈ C, v ∈ F h) → u = p) :
    ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some p ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ A ∨ (x ∈ B ∧ ∀ y ∈ C, y ∉ F x)) ∧ A.length ≤ Q.length := by
  classical
  let I := B.filter fun h => ∀ y ∈ C, y ∉ F h
  have sub : I ⊆ B := filter_subset _ _
  have cv : ∀ x ∈ A, x ≠ p → ∃ h ∈ I, x ∈ F h := by
    intro x m d
    obtain ⟨h,i,f⟩ := cov x (List.mem_append_left _ m)
    exact ⟨h,mem_filter.mpr ⟨i,fun y c g => d (single h i x m f ⟨y,c,g⟩)⟩,f⟩
  have sz : ∀ h ∈ I, h ∉ A ∧ 3 ≤ (F h).card ∧ F h ⊆ A.toFinset := by
    intro h i
    obtain ⟨o,f,z⟩ := size h (sub i)
    refine ⟨fun m => o (List.mem_append_left _ m),f,?_⟩
    intro x m
    have alt := List.mem_append.mp (List.mem_toFinset.mp (z m))
    exact List.mem_toFinset.mpr (alt.resolve_right fun c => (mem_filter.mp i).2 x c m)
  obtain ⟨Q,qn,qh,qt,qc,qm,ql⟩ := reach A s p I F len nd.of_append_left ah pa ac cv sz
    (fun h m => link h (sub m)) (fun W wn ws wt wc wm =>
      ab W wn ws wt wc (fun x m => (wm x m).imp_right (fun i => sub i)))
  exact ⟨Q,qn,qh,qt,qc,fun x m => (qm x m).imp_right fun i => mem_filter.mp i,ql⟩

lemma other_arm {n k : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {A C : List V} {s : V} {B : Finset V} {F : V → Finset V}
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    (nd : (A ++ C).Nodup) (ah : A.head? = some s) (ac : A.IsChain R)
    (cov : ∀ x ∈ A ++ C, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ A ++ C ∧ 3 ≤ (F h).card ∧ F h ⊆ (A ++ C).toFinset)
    (link : ∀ h ∈ B, ∀ x ∈ F h, R x h)
    (ab : ∀ Q : List V, Q.Nodup → Q.head? = A.head? → Q.getLast? = A.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ A ∨ x ∈ B) → Q.length ≤ A.length)
    (reach : ∀ (M : List V) (u p : V) (I : Finset V) (D : V → Finset V),
      M.length < k → M.Nodup → M.head? = some u → p ∈ M → M.IsChain R →
      (∀ x ∈ M, x ≠ p → ∃ h ∈ I, x ∈ D h) →
      (∀ h ∈ I, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      (∀ h ∈ I, ∀ x ∈ D h, R x h) →
      (∀ Q : List V, Q.Nodup → Q.head? = M.head? → Q.getLast? = M.getLast? →
        Q.IsChain R → (∀ x ∈ Q, x ∈ M ∨ x ∈ I) → Q.length ≤ M.length) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some u ∧ Q.getLast? = some p ∧
        Q.IsChain R ∧ (∀ x ∈ Q, x ∈ M ∨ x ∈ I) ∧ M.length ≤ Q.length)
    (lt : A.length + 1 < n) (len : A.length < k)
    {h : V} (hb : h ∈ B) (ha : ∃ x ∈ A, x ∈ F h) (hc : ∃ x ∈ C, x ∈ F h)
    (pin : ∀ g ∈ B, g ≠ h → (∃ y ∈ C, y ∈ F g) →
      ∀ u ∈ A, u ∈ F g → ∀ v ∈ A, v ∈ F h → u = v) :
    ∃ p ∈ A, p ∈ F h ∧ ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some p ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ A ∨ (x ∈ B ∧ ∀ y ∈ C, y ∉ F x)) ∧ A.length ≤ Q.length := by
  by_cases one : (F h ∩ A.toFinset).card ≤ 1
  · obtain ⟨p,pm,pf⟩ := ha
    refine ⟨p,pm,pf,one_arm reach nd ah ac cov size link ab len pm ?_⟩
    intro g m u a f cross
    by_cases eq : g = h
    · subst g
      exact card_le_one.mp one u (mem_inter.mpr ⟨f,List.mem_toFinset.mpr a⟩)
        p (mem_inter.mpr ⟨pf,List.mem_toFinset.mpr pm⟩)
    exact pin g m eq cross u a f p pm pf
  have only (g : V) (m : g ∈ B) (a : ∃ x ∈ A, x ∈ F g) (c : ∃ y ∈ C, y ∈ F g) : g = h := by
    by_contra ne
    obtain ⟨u,p,f⟩ := a
    apply one
    refine card_le_one.mpr ?_
    intro x r y z
    have eq := pin g m ne c u p f
    exact (eq x (List.mem_toFinset.mp (mem_inter.mp r).2) (mem_inter.mp r).1).symm.trans
      (eq y (List.mem_toFinset.mp (mem_inter.mp z).2) (mem_inter.mp z).1)
  obtain ⟨g,m,c,p,a,f,Q,qn,qs,qt,qc,qm,ql⟩ :=
    rich_arm short sym nd ah ac cov size link ab lt ⟨h,hb,ha,hc⟩
      (fun g m a c => by rw [only g m a c]; omega)
  have e := only g m ⟨p,a,f⟩ c
  subst g
  refine ⟨p,a,f,Q,qn,qs,qt,qc,?_,ql⟩
  intro x i
  exact (qm x i).imp_right fun r => ⟨r.1,fun y b d => r.2.1 (only x r.1 r.2.2 ⟨y,b,d⟩)⟩

omit [DecidableEq V] in
lemma join_arms {A C : List V} {s t u v h : V} {B : Finset V} {F : V → Finset V}
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    (nd : (A ++ C).Nodup)
    (out : ∀ g ∈ B, g ∉ A ++ C)
    (hb : h ∈ B) (hu : R u h) (hv : R v h)
    (ha : ∃ y ∈ A, y ∈ F h)
    {P Q : List V} (pn : P.Nodup) (ps : P.head? = some s) (pu : P.getLast? = some u)
    (pc : P.IsChain R) (pm : ∀ x ∈ P, x ∈ A ∨ (x ∈ B ∧ x ≠ h ∧ ∃ y ∈ A, y ∈ F x))
    (pl : A.length ≤ P.length)
    (qn : Q.Nodup) (qt : Q.head? = some t) (qv : Q.getLast? = some v)
    (qc : Q.IsChain R) (qm : ∀ x ∈ Q, x ∈ C ∨ (x ∈ B ∧ ∀ y ∈ A, y ∉ F x))
    (ql : C.length ≤ Q.length) :
    ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ A ++ C ∨ x ∈ B) ∧ A.length + C.length < Q.length := by
  have hp : h ∉ P := by
    intro m
    rcases pm h m with a|b
    · exact out _ hb (List.mem_append_left _ a)
    exact b.2.1 rfl
  obtain ⟨wn,ws,wh,wc⟩ := concat_one pn ps pu pc hp hu
  have wp (x : V) (m : x ∈ P ++ [h]) : x ∈ A ∨ (x ∈ B ∧ ∃ y ∈ A, y ∈ F x) := by
    rcases List.mem_append.mp m with a|b
    · exact (pm x a).imp_right fun r => ⟨r.1,r.2.2⟩
    have xh : x = h := by simpa using b
    exact Or.inr (xh.symm ▸ And.intro hb ha)
  have dis (x : V) (m : x ∈ P ++ [h]) (y : V) (f : y ∈ Q.reverse) : x ≠ y := by
    intro e
    subst y
    rcases wp x m with a|⟨b,l,a,j⟩ <;> rcases qm x (List.mem_reverse.mp f) with c|d
    · exact (List.nodup_append.mp nd).2.2 x a x c rfl
    · exact out _ d.1 (List.mem_append_left _ a)
    · exact out _ b (List.mem_append_right _ c)
    · exact d.2 l a j
  refine ⟨P ++ [h] ++ Q.reverse,List.nodup_append.mpr ⟨wn,List.nodup_reverse.mpr qn,dis⟩,
    ?_,?_,List.isChain_append.mpr ⟨wc,?_,?_⟩,?_,?_⟩
  · rw [List.head?_append,ws]; rfl
  · rw [List.getLast?_append,List.getLast?_reverse,qt]; rfl
  · exact List.isChain_reverse.mpr (qc.imp fun _ _ m => sym _ _ m)
  · intro x m y f
    have e : h = x := Option.some.inj (wh.symm.trans m)
    have z : v = y := Option.some.inj ((List.head?_reverse.trans qv).symm.trans f)
    exact e ▸ z ▸ sym v h hv
  · intro x m
    rcases List.mem_append.mp m with a|b
    · exact (wp x a).imp (List.mem_append_left _) And.left
    exact (qm x (List.mem_reverse.mp b)).imp (List.mem_append_right _) And.left
  · simp only [List.length_append,List.length_reverse,List.length_singleton]
    omega

lemma bridge_left {n k : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    {A C : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    (nd : (A ++ C).Nodup) (ah : A.head? = some s) (ch : C.head? = some t)
    (ac : A.IsChain R) (cc : C.IsChain R)
    (cov : ∀ x ∈ A ++ C, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ A ++ C ∧ 3 ≤ (F h).card ∧ F h ⊆ (A ++ C).toFinset)
    (link : ∀ h ∈ B, ∀ x ∈ F h, R x h)
    (ab : ∀ Q : List V, Q.Nodup → Q.head? = A.head? → Q.getLast? = A.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ A ∨ x ∈ B) → Q.length ≤ A.length)
    (cb : ∀ Q : List V, Q.Nodup → Q.head? = C.head? → Q.getLast? = C.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ C ∨ x ∈ B) → Q.length ≤ C.length)
    (reach : ∀ (M : List V) (u p : V) (I : Finset V) (D : V → Finset V),
      M.length < k → M.Nodup → M.head? = some u → p ∈ M → M.IsChain R →
      (∀ x ∈ M, x ≠ p → ∃ h ∈ I, x ∈ D h) →
      (∀ h ∈ I, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      (∀ h ∈ I, ∀ x ∈ D h, R x h) →
      (∀ Q : List V, Q.Nodup → Q.head? = M.head? → Q.getLast? = M.getLast? →
        Q.IsChain R → (∀ x ∈ Q, x ∈ M ∨ x ∈ I) → Q.length ≤ M.length) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some u ∧ Q.getLast? = some p ∧
        Q.IsChain R ∧ (∀ x ∈ Q, x ∈ M ∨ x ∈ I) ∧ M.length ≤ Q.length)
    (al : A.length + 1 < n) (cl : C.length + 1 < n) (ck : C.length < k)
    (cross : ∃ h ∈ B, (∃ x ∈ A, x ∈ F h) ∧ (∃ v ∈ C, v ∈ F h))
    (big : ∀ h ∈ B, (∃ x ∈ A, x ∈ F h) → (∃ x ∈ C, x ∈ F h) →
      2 ≤ (F h ∩ A.toFinset).card)
    (none : ¬∃ h g u v p q, (h ∈ B ∧ u ∈ A ∧ u ∈ F h ∧ v ∈ C ∧ v ∈ F h) ∧
      (g ∈ B ∧ p ∈ A ∧ p ∈ F g ∧ q ∈ C ∧ q ∈ F g) ∧ h ≠ g ∧ u ≠ p ∧ v ≠ q) :
    ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ A ++ C ∨ x ∈ B) ∧ A.length + C.length < Q.length := by
  obtain ⟨h,hb,hc,u,ua,uf,P,pn,ps,pu,pc,pm,pl⟩ := rich_arm short sym nd ah ac cov size link ab al cross big
  have revcov : ∀ x ∈ C ++ A, ∃ h ∈ B, x ∈ F h := by
    simpa only [List.mem_append, or_comm] using cov
  have revsize : ∀ h ∈ B, h ∉ C ++ A ∧ 3 ≤ (F h).card ∧ F h ⊆ (C ++ A).toFinset := by
    simpa only [List.mem_append, List.toFinset_append, or_comm,union_comm] using size
  obtain ⟨v,_,vf,Q,qn,qt,qv,qc,qm,ql⟩ :=
    other_arm short sym (List.nodup_append_comm.mp nd) ch cc revcov revsize link cb reach cl ck
      hb hc ⟨u,ua,uf⟩ (by
        rintro g m d ⟨y,ya,yf⟩ x xc xf z zc zf
        by_contra xz
        obtain ⟨l,lf,r,rf,lr⟩ := one_lt_card.mp (big h hb ⟨u,ua,uf⟩ hc)
        have pick : ∃ w ∈ A, w ∈ F h ∧ w ≠ y := by
          by_cases e : l = y
          · exact ⟨r,List.mem_toFinset.mp (mem_inter.mp rf).2,(mem_inter.mp rf).1,by grind⟩
          exact ⟨l,List.mem_toFinset.mp (mem_inter.mp lf).2,(mem_inter.mp lf).1,e⟩
        obtain ⟨w,wa,wf,wy⟩ := pick
        exact none ⟨g,h,y,x,w,z,⟨m,ya,yf,xc,xf⟩,⟨hb,wa,wf,zc,zf⟩,d,wy.symm,xz⟩)
  exact join_arms sym nd (fun g m => (size g m).1) hb (link h hb u uf) (link h hb v vf)
    (F:=F) ⟨u,ua,uf⟩ pn ps pu pc pm pl qn qt qv qc qm ql

set_option maxHeartbeats 1100000 in
/-- Either two crossing jumps can be chosen disjointly, or the two sides
can be joined with a strict surplus using one crossing label. The input
orders both run from the desired ends towards their respective exits. -/
lemma bridge {n k : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    {A C : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    (nd : (A ++ C).Nodup) (ah : A.head? = some s) (ch : C.head? = some t)
    (ac : A.IsChain R) (cc : C.IsChain R)
    (cov : ∀ x ∈ A ++ C, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ A ++ C ∧ 3 ≤ (F h).card ∧ F h ⊆ (A ++ C).toFinset)
    (link : ∀ h ∈ B, ∀ x ∈ F h, R x h)
    (ab : ∀ Q : List V, Q.Nodup → Q.head? = A.head? → Q.getLast? = A.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ A ∨ x ∈ B) → Q.length ≤ A.length)
    (cb : ∀ Q : List V, Q.Nodup → Q.head? = C.head? → Q.getLast? = C.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ C ∨ x ∈ B) → Q.length ≤ C.length)
    (reach : ∀ (M : List V) (u p : V) (I : Finset V) (D : V → Finset V),
      M.length < k → M.Nodup → M.head? = some u → p ∈ M → M.IsChain R →
      (∀ x ∈ M, x ≠ p → ∃ h ∈ I, x ∈ D h) →
      (∀ h ∈ I, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      (∀ h ∈ I, ∀ x ∈ D h, R x h) →
      (∀ Q : List V, Q.Nodup → Q.head? = M.head? → Q.getLast? = M.getLast? →
        Q.IsChain R → (∀ x ∈ Q, x ∈ M ∨ x ∈ I) → Q.length ≤ M.length) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some u ∧ Q.getLast? = some p ∧
        Q.IsChain R ∧ (∀ x ∈ Q, x ∈ M ∨ x ∈ I) ∧ M.length ≤ Q.length)
    (al : A.length + 1 < n) (cl : C.length + 1 < n)
    (ak : A.length < k) (ck : C.length < k) :
    (∃ h g u v p q, (h ∈ B ∧ u ∈ A ∧ u ∈ F h ∧ v ∈ C ∧ v ∈ F h) ∧
      (g ∈ B ∧ p ∈ A ∧ p ∈ F g ∧ q ∈ C ∧ q ∈ F g) ∧ h ≠ g ∧ u ≠ p ∧ v ≠ q) ∨
    (∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ A ++ C ∨ x ∈ B) ∧ A.length + C.length < Q.length) := by
  classical
  by_cases fork : ∃ h g u v p q, (h ∈ B ∧ u ∈ A ∧ u ∈ F h ∧ v ∈ C ∧ v ∈ F h) ∧
      (g ∈ B ∧ p ∈ A ∧ p ∈ F g ∧ q ∈ C ∧ q ∈ F g) ∧ h ≠ g ∧ u ≠ p ∧ v ≠ q
  · exact Or.inl fork
  right
  have cross : ∃ h ∈ B, (∃ x ∈ A, x ∈ F h) ∧ (∃ v ∈ C, v ∈ F h) := by
    obtain ⟨x,xa,e⟩ := exposed short sym (by omega : A.length < n) nd.of_append_left ac
      (fun h m y => (size h m).1 (List.mem_append_left _ y)) link ab
      (fun z => by simp [z] at ah)
    obtain ⟨h,m,f⟩ := cov x (List.mem_append_left _ xa)
    refine ⟨h,m,⟨x,xa,f⟩,?_⟩
    by_contra bad
    have sub : F h ⊆ F h ∩ A.toFinset := by
      intro y k
      have yac := List.mem_append.mp (List.mem_toFinset.mp ((size h m).2.2 k))
      exact mem_inter.mpr ⟨k,List.mem_toFinset.mpr (yac.resolve_right (fun q => bad ⟨y,q,k⟩))⟩
    have lo := (size h m).2.1
    have hi := le_trans (card_le_card sub) (e h m f)
    omega
  by_cases big : ∀ h ∈ B, (∃ x ∈ A, x ∈ F h) → (∃ x ∈ C, x ∈ F h) →
      2 ≤ (F h ∩ A.toFinset).card
  · exact bridge_left short sym nd ah ch ac cc cov size link ab cb reach al cl ck cross big fork
  push Not at big
  obtain ⟨h,m,ha,hc,smallA⟩ := big
  have wide (g : V) (j : g ∈ B) :
      3 ≤ (F g ∩ A.toFinset).card + (F g ∩ C.toFinset).card := by
    have sub : F g ⊆ (F g ∩ A.toFinset) ∪ (F g ∩ C.toFinset) := by
      intro x i
      rcases List.mem_append.mp (List.mem_toFinset.mp ((size g j).2.2 i)) with p|p
      · exact mem_union_left _ (mem_inter.mpr ⟨i,List.mem_toFinset.mpr p⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨i,List.mem_toFinset.mpr p⟩)
    exact (size g j).2.1.trans ((card_le_card sub).trans (card_union_le _ _))
  have diff {D : List V} {i : V} (l : 2 ≤ (F i ∩ D.toFinset).card) (x : V) :
      ∃ y ∈ D, y ∈ F i ∧ y ≠ x := by
    obtain ⟨p,r,q,w,ne⟩ := one_lt_card.mp l
    by_cases e : p = x
    · exact ⟨q,List.mem_toFinset.mp (mem_inter.mp w).2,(mem_inter.mp w).1,by grind⟩
    exact ⟨p,List.mem_toFinset.mp (mem_inter.mp r).2,(mem_inter.mp r).1,e⟩
  have large : ∀ h ∈ B, (∃ x ∈ C, x ∈ F h) → (∃ x ∈ A, x ∈ F h) →
      2 ≤ (F h ∩ C.toFinset).card := by
    rintro g j ⟨v,vc,vf⟩ _
    by_contra smallC
    obtain ⟨u,ua,uf⟩ := ha
    have h1 := wide h m
    have h2 := wide g j
    have d : h ≠ g := by intro e; subst g; omega
    obtain ⟨x,xa,xf,xu⟩ := diff (D := A) (i := g) (by omega) u
    obtain ⟨y,yc,yf,yv⟩ := diff (D := C) (i := h) (by omega) v
    exact fork ⟨h,g,u,y,x,v,⟨m,ua,uf,yc,yf⟩,⟨j,xa,xf,vc,vf⟩,d,xu.symm,yv⟩
  have rcov : ∀ x ∈ C ++ A, ∃ h ∈ B, x ∈ F h := by
    simpa only [List.mem_append, or_comm] using cov
  have rsize : ∀ h ∈ B, h ∉ C ++ A ∧ 3 ≤ (F h).card ∧ F h ⊆ (C ++ A).toFinset := by
    simpa only [List.mem_append, List.toFinset_append, or_comm,union_comm] using size
  obtain ⟨Q,qn,qt,qs,qc,qm,ql⟩ := bridge_left short sym (List.nodup_append_comm.mp nd)
    ch ah cc ac rcov rsize link cb ab reach cl al ak ⟨h,m,hc,ha⟩ large (by
      rintro ⟨g,j,v,u,q,p,⟨i,v1,v2,u1,u2⟩,⟨l,q1,q2,p1,p2⟩,d,e,f⟩
      exact fork ⟨g,j,u,v,p,q,⟨i,u1,u2,v1,v2⟩,⟨l,p1,p2,q1,q2⟩,d,f,e⟩)
  exact ⟨Q.reverse,List.nodup_reverse.mpr qn,List.head?_reverse.trans qs,
    List.getLast?_reverse.trans qt,List.isChain_reverse.mpr (qc.imp fun _ _ r => sym _ _ r),
    by simpa only [List.mem_reverse,List.mem_append,or_comm] using qm,
    by simpa only [List.length_reverse,Nat.add_comm] using ql⟩

/-! ## One missing position -/

omit [DecidableEq V] in
/-- Put back a missing position if its shortcut occurs in either direction.
Only one copy is needed because the input list is simple. -/
lemma restore {R J : V → V → Prop} {a b p : V}
    (back : ∀ x y, J x y → (¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)) → R x y)
    (ap : R a p) (pb : R p b) (bp : R b p) (pa : R p a)
    {Q : List V} (nd : Q.Nodup) (np : p ∉ Q) (walk : Q.IsChain J) :
    Q.IsChain (fun x y => ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)) ∨
    ∃ W : List V, W.Nodup ∧ W.head? = Q.head? ∧ W.getLast? = Q.getLast? ∧ W.IsChain R ∧
      W ⊆ p :: Q ∧ W.length = Q.length + 1 := by
  induction Q with
  | nil => left; simp
  | cons x l ih =>
    cases l with
    | nil => left; simp
    | cons y l =>
      obtain ⟨nx,nn⟩ := List.nodup_cons.mp nd
      obtain ⟨px,pn⟩ := not_or.mp (np ∘ List.mem_cons.mpr)
      obtain ⟨j,t⟩ := List.isChain_cons_cons.mp walk
      by_cases ok : ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)
      · rcases ih nn pn t with c|⟨W,wn,wh,wt,wc,ws,wl⟩
        · exact Or.inl (List.isChain_cons_cons.mpr ⟨ok,c⟩)
        right
        have fresh : x ∉ W := by
          intro m
          exact nx ((List.mem_cons.mp (ws m)).resolve_left (Ne.symm px))
        refine ⟨x::W,List.nodup_cons.mpr ⟨fresh,wn⟩,rfl,?_,?_,?_,by simp [wl]⟩
        · obtain ⟨z,rfl⟩ := List.head?_eq_some_iff.mp wh
          exact List.getLast?_cons_cons.trans (wt.trans List.getLast?_cons_cons.symm)
        · obtain ⟨z,rfl⟩ := List.head?_eq_some_iff.mp wh
          exact List.isChain_cons_cons.mpr ⟨back x y j ok,wc⟩
        · intro u m
          rcases List.mem_cons.mp m with rfl|h
          · simp
          have k := ws h
          simp only [List.mem_cons] at k ⊢
          tauto
      · have xy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by tauto
        have cr : (y::l).IsChain R := by
          apply chain_edges.mpr
          intro v w e
          obtain ⟨m,h⟩ := pairs e
          have xv : v ≠ x := fun f => nx (f ▸ m)
          have xw : w ≠ x := fun f => nx (f ▸ h)
          exact back v w (chain_edges.mp t v w e) (by grind)
        have xp : R x p := xy.elim (fun e => e.1.symm ▸ ap) (fun e => e.1.symm ▸ bp)
        have py : R p y := xy.elim (fun e => e.2.symm ▸ pb) (fun e => e.2.symm ▸ pa)
        right
        refine ⟨x::p::y::l,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨pn,nn⟩⟩,rfl,
          by simp only [List.getLast?_cons_cons],
          List.isChain_cons_cons.mpr ⟨xp,List.isChain_cons_cons.mpr ⟨py,cr⟩⟩,?_,rfl⟩
        · rw [List.mem_cons,not_or]
          exact ⟨Ne.symm px,nx⟩
        · intro u m
          simp only [List.mem_cons] at m ⊢
          tauto

omit [DecidableEq V] in
lemma across {R : V → V → Prop} {A C : List V} {a b : V}
    (ac : A.IsChain R) (cc : C.IsChain R) (at' : A.getLast? = some a) (ch : C.head? = some b)
    {x y : V} (e : (x,y) ∈ (A ++ C).zip (A ++ C).tail) : R x y ∨ x = a ∧ y = b := by
  refine (chain_edges (L := A ++ C) (R := fun u v => R u v ∨ u = a ∧ v = b)).mp ?_ x y e
  refine List.isChain_append.mpr ⟨ac.imp (fun _ _ h => Or.inl h),
    cc.imp (fun _ _ h => Or.inl h),?_⟩
  simp [at',ch]

set_option maxHeartbeats 1800000 in
/-- Close the one-hole argument by suppressing the hole. Unless the two
sides already have a joining path, the suppressed cover has maximum
gain exactly one, and no winner uses the shortcut. -/
lemma seam [Fintype V] (unit : H2) {n : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {A C : List V} {B : Finset V} {F : V → Finset V} {s t a b p : V}
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    (ah : A.head? = some s) (az : A.getLast? = some a)
    (ch : C.head? = some b) (cz : C.getLast? = some t)
    (nd : (A ++ C).Nodup) (ac : A.IsChain R) (cc : C.IsChain R)
    (ap : R a p) (bp : R b p) (fresh : p ∉ A ++ C) (pb : p ∉ B)
    (cov : ∀ x ∈ A ++ C, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ A ++ C ∧ 3 ≤ (F h).card ∧ F h ⊆ (A ++ C).toFinset)
    (link : ∀ h ∈ B, ∀ x ∈ F h, R x h)
    (lt : (A ++ C).length < n)
    (fork : ∃ h g u v p q, (h ∈ B ∧ u ∈ A ∧ u ∈ F h ∧ v ∈ C ∧ v ∈ F h) ∧
      (g ∈ B ∧ p ∈ A ∧ p ∈ F g ∧ q ∈ C ∧ q ∈ F g) ∧ h ≠ g ∧ u ≠ p ∧ v ≠ q)
    (ex : ∀ M : List V, M.IsInfix A ∨ M.IsInfix C → M ≠ [] →
      ∃ x ∈ M, ∀ h ∈ B, x ∈ F h → (F h ∩ M.toFinset).card ≤ 2)
    (bound : ∀ Q : List V, Q.Nodup → Q.head? = (A ++ p::C).head? → Q.getLast? = (A ++ p::C).getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ (A ++ p::C) ∨ x ∈ B) → Q.length ≤ (A ++ p::C).length) :
    ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some p ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ (A ++ p::C) ∨ x ∈ B) ∧ (A ++ p::C).length ≤ Q.length := by
  let M := A ++ C
  let L := A ++ p::C
  let J := (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
    (x ∈ B ∧ y ∈ F x) ∨ (y ∈ B ∧ x ∈ F y))
  let keep := fun x y => ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)
  let path := fun Q : List V =>
    Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧ Q.IsChain J
  have lm : L.length = M.length + 1 := by simp [L,M,Nat.add_assoc]
  have ls : L.head? = some s := by unfold L; rw [List.head?_append,ah]; rfl
  have lz : L.getLast? = some t := by
    unfold L
    obtain ⟨l,e⟩ := List.head?_eq_some_iff.mp ch
    rw [List.getLast?_append,e,List.getLast?_cons_cons,← e,cz]
    rfl
  have ms : M.head? = some s := by unfold M; rw [List.head?_append,ah]; rfl
  have mz : M.getLast? = some t := by unfold M; rw [List.getLast?_append,cz]; rfl
  have localR : ∀ x y, J x y → keep x y → R x y := by
    intro x y edge avoid
    rcases edge with (e|e)|⟨i,m⟩|⟨i,m⟩
    · exact (across ac cc az ch e).resolve_right avoid.1
    · exact sym y x ((across ac cc az ch e).resolve_right
        (fun h => avoid.2 ⟨h.2,h.1⟩))
    · exact sym y x (link x i y m)
    · exact link y i x m
  have include_point (x : V) (m : x ∈ M ∨ x ∈ B) : x ∈ L ∨ x ∈ B := by
    apply m.imp_left
    intro mx
    simp only [M,List.mem_append] at mx
    simp only [L,List.mem_append,List.mem_cons]
    tauto
  have bp' : ∀ Q, path Q → M.length < Q.length → Q.length = M.length + 1 ∧ Q.IsChain keep := by
    rintro Q ⟨qn,qs,qt,qc⟩ long
    have qm := path_mem (fun h i => (size h i).2.2) (qs.trans ms.symm) qc
    have np : p ∉ Q := fun m => (qm p m).elim fresh pb
    rcases restore localR ap (sym _ _ bp) bp (sym _ _ ap) qn np qc with k|⟨W,wn,ws,wt,wc,sub,wl⟩
    · have qr : Q.IsChain R := chain_edges.mpr fun x y e =>
        localR x y (chain_edges.mp qc x y e) (chain_edges.mp k x y e)
      have bd := bound Q qn (qs.trans ls.symm) (qt.trans lz.symm) qr
        (fun x m => include_point x (qm x m))
      change Q.length ≤ L.length at bd
      exact ⟨by omega,k⟩
    · have bd := bound W wn (ws.trans (qs.trans ls.symm)) (wt.trans (qt.trans lz.symm)) wc (by
        intro x m
        rcases List.mem_cons.mp (sub m) with rfl|u
        · exact Or.inl (by simp)
        exact include_point x (qm x u))
      change W.length ≤ L.length at bd
      omega
  obtain ⟨Q,qn,qs,qt,qc,ql⟩ := short _ s t B F lt nd ms mz cov size
  have best : ∃ Q, path Q ∧ Q.length = M.length + 1 :=
    ⟨Q,⟨qn,qs,qt,qc⟩,(bp' _ ⟨qn,qs,qt,qc⟩ ql).1⟩
  obtain ⟨W,wn,ws,wt,wc,wl⟩ := unit V A C s t a b B F nd ah cz az ch cov size fork ex best bp'
  have wr : W.IsChain R := wc.imp fun x y h => localR x y h.1 h.2
  have wm := path_mem (fun h i => (size h i).2.2) (ws.trans ms.symm)
    (show W.IsChain J from wc.imp fun _ _ h => h.1)
  have np : p ∉ W := fun m => (wm p m).elim fresh pb
  have result (v : V) (e : W.getLast? = some v) (j : R v p) :
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some p ∧
      Q.IsChain R ∧ (∀ x ∈ Q, x ∈ (A ++ p::C) ∨ x ∈ B) ∧ (A ++ p::C).length ≤ Q.length := by
    obtain ⟨d,h,l,c⟩ := concat_one wn ws e wr np j
    refine ⟨_,d,h,l,c,?_,?_⟩
    · intro x m
      rcases List.mem_append.mp m with k|k
      · exact include_point x (wm x k)
      exact Or.inl (by simp at k; simp [k])
    · change L.length ≤ _
      have len : (W ++ [p]).length = W.length + 1 := by simp
      rw [lm,len]
      exact Nat.succ_le_succ wl
  exact wt.elim (fun e => result a e ap) (fun e => result b e bp)

set_option maxHeartbeats 1800000 in
/-- A side covered except at one point. Either it can already be improved
between its ends, or the free end can be brought to the missing point
without shortening. Here the first possibility is excluded by the bound. -/
lemma puncture [Fintype V] (unit : H2) {n : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {R : V → V → Prop} (sym : ∀ x y, R x y → R y x) (k : ℕ) (le : k ≤ n) :
    ∀ (M : List V) (u p : V) (I : Finset V) (D : V → Finset V),
      M.length < k → M.Nodup → M.head? = some u → p ∈ M → M.IsChain R →
      (∀ x ∈ M, x ≠ p → ∃ h ∈ I, x ∈ D h) →
      (∀ h ∈ I, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      (∀ h ∈ I, ∀ x ∈ D h, R x h) →
      (∀ Q : List V, Q.Nodup → Q.head? = M.head? → Q.getLast? = M.getLast? →
        Q.IsChain R → (∀ x ∈ Q, x ∈ M ∨ x ∈ I) → Q.length ≤ M.length) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some u ∧ Q.getLast? = some p ∧
        Q.IsChain R ∧ (∀ x ∈ Q, x ∈ M ∨ x ∈ I) ∧ M.length ≤ Q.length := by
  induction k with
  | zero =>
    intro M u p I D len
    omega
  | succ k ih =>
    intro M s p B F len nd head pm sp cov size link bound
    have mt : M.length < n := by omega
    have out : ∀ h ∈ B, h ∉ M := fun h m => (size h m).1
    have pb : p ∉ B := fun m => out p m pm
    have hole (h : V) (i : h ∈ B) : p ∉ F h := by
      intro ph
      have allx : ∀ x ∈ M, ∃ g ∈ B, x ∈ F g := by
        intro x m
        by_cases e : x = p
        · exact ⟨h,i,e.symm ▸ ph⟩
        exact cov x m e
      have z := List.getLast?_eq_some_getLast (show M ≠ [] from fun e => by simp [e] at pm)
      obtain ⟨Q,d,a,b,c,u,r⟩ := smaller short mt nd head z allx size sym sp link
      exact r.not_ge (bound _ d (a.trans head.symm) (b.trans z.symm) c u)
    obtain ⟨A,C,rfl⟩ := List.mem_iff_append.mp pm
    have ia : A.IsInfix (A ++ p::C) := List.infix_append_left
    have ic : C.IsInfix (A ++ p::C) := by
      exact ⟨A ++ [p],[],by simp⟩
    have exp : ∀ U : List V, U.IsInfix A ∨ U.IsInfix C → U ≠ [] →
        ∃ x ∈ U, ∀ h ∈ B, x ∈ F h → (F h ∩ U.toFinset).card ≤ 2 := by
      intro U e ne
      have i : U.IsInfix (A ++ p::C) :=
        e.elim (fun h => h.trans ia) (fun h => h.trans ic)
      exact exposed short sym (i.length_le.trans_lt mt) (i.nodup nd) (infix_chain i sp)
        (fun h m f => out h m (i.subset f)) link (bound_part nd sp out bound i) ne
    obtain ⟨an,rn,dis⟩ := List.nodup_append.mp nd
    have pn := rn.notMem
    have fresh : p ∉ A ++ C := fun m =>
      (List.mem_append.mp m).elim (fun a => dis p a p List.mem_cons_self rfl) pn
    have small : ∀ x ∈ A ++ C, x ∈ A ++ p::C := by
      intro x m
      exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (List.mem_cons_of_mem _))
    have cv : ∀ x ∈ A ++ C, ∃ h ∈ B, x ∈ F h :=
      fun x m => cov x (small x m) fun e => fresh (e ▸ m)
    have sz : ∀ h ∈ B, h ∉ A ++ C ∧ 3 ≤ (F h).card ∧ F h ⊆ (A ++ C).toFinset := by
      intro h m
      refine ⟨fun r => out h m (small _ r),(size h m).2.1,?_⟩
      intro x f
      have v := List.mem_toFinset.mp ((size h m).2.2 f)
      have e : x ≠ p := fun eq => hole h m (eq ▸ f)
      simpa [e] using v
    by_cases ce : C = []
    · subst C
      exact ⟨_,nd,head,List.getLast?_concat,sp,fun _ h => Or.inl h,le_rfl⟩
    have ae : A ≠ [] := by
      intro z
      subst A
      simp only [List.nil_append] at cv sz
      obtain ⟨x,m,kx⟩ := exp C (Or.inr ⟨[],[],by simp⟩) ce
      obtain ⟨h,i,f⟩ := cv x m
      have smallrow := kx h i f
      rw [inter_eq_left.mpr (sz h i).2.2] at smallrow
      have big := (sz h i).2.1
      omega
    have sh := (List.head?_append_of_ne_nil A ae).symm.trans head
    let a := A.getLast ae
    let b := C.head ce
    have az : A.getLast? = some a := List.getLast?_eq_some_getLast ae
    have ch : C.head? = some b := List.head?_eq_some_head ce
    have cz := List.getLast?_eq_some_getLast ce
    have ap : R a p := (List.isChain_append.mp sp).2.2 a az p rfl
    have bp : R b p := by
      obtain ⟨l,e⟩ := List.head?_eq_some_iff.mp ch
      have d := (List.isChain_append.mp sp).2.1
      rw [e] at d
      exact sym _ _ (List.isChain_cons_cons.mp d).1
    have ac := infix_chain ia sp
    have cc := infix_chain ic sp
    have nc : (A ++ C).Nodup := List.nodup_append.mpr
      ⟨an,rn.tail,fun x m y f => dis x m y (List.mem_cons_of_mem _ f)⟩
    have la : A.length + 1 ≤ k := by
      simp only [List.length_append,List.length_cons] at len
      omega
    have lc : C.length + 1 ≤ k := by
      simp only [List.length_append,List.length_cons] at len
      omega
    have ar := bound_part nd sp out bound ia
    have cr := bound_part nd sp out bound ic
    rcases bridge short sym nc sh ch ac cc cv sz link ar cr (ih (by omega))
        (by omega) (by omega) (by omega) (by omega) with fork|alt
    · exact seam unit short sym sh az ch cz nc ac cc ap bp fresh pb cv sz link
        (by simp only [List.length_append,List.length_cons] at mt ⊢; omega) fork exp bound
    · obtain ⟨Q,qn,qs,qt,qc,qm,ql⟩ := alt
      have np : p ∉ Q := fun m => (qm p m).elim fresh pb
      obtain ⟨d,h,l,c⟩ := concat_one qn qs qt qc np bp
      refine ⟨_,d,h,l,c,?_,?_⟩
      · intro x m
        rcases List.mem_append.mp m with j|j
        · exact (qm x j).imp_left (small x)
        exact Or.inl (by simp at j; simp [j])
      · simp only [List.length_append,List.length_cons]
        omega

/-! ## The least failing length -/

lemma robust [Fintype V] (unit : H2) {n : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {A C : List V} {B : Finset V} {F : V → Finset V} {R : V → V → Prop}
    (sym : ∀ x y, R x y → R y x)
    (nd : (A ++ C).Nodup) (sp : (A ++ C).IsChain R)
    (cov : ∀ x ∈ A ++ C, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ A ++ C ∧ 3 ≤ (F h).card ∧ F h ⊆ (A ++ C).toFinset)
    (link : ∀ h ∈ B, ∀ x ∈ F h, R x h)
    (bound : ∀ Q : List V, Q.Nodup → Q.head? = (A ++ C).head? → Q.getLast? = (A ++ C).getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ (A ++ C) ∨ x ∈ B) → Q.length ≤ (A ++ C).length)
    (len : (A ++ C).length = n) (al : 2 ≤ A.length) (cl : 2 ≤ C.length) :
    ∃ h g u v p q, (h ∈ B ∧ u ∈ A ∧ u ∈ F h ∧ v ∈ C ∧ v ∈ F h) ∧
      (g ∈ B ∧ p ∈ A ∧ p ∈ F g ∧ q ∈ C ∧ q ∈ F g) ∧ h ≠ g ∧ u ≠ p ∧ v ≠ q := by
  have out : ∀ h ∈ B, h ∉ A ++ C := fun h m => (size h m).1
  have ab := bound_part nd sp out bound (U := A) List.infix_append_left
  have cb := bound_part nd sp out bound (U := C) List.infix_append_right
  have ac := (List.isChain_append.mp sp).1
  have cc := (List.isChain_append.mp sp).2.1
  have ah := List.head?_eq_some_head (show A ≠ [] from fun e => by simp [e] at al)
  have ct := List.getLast?_eq_some_getLast (show C ≠ [] from fun e => by simp [e] at cl)
  have rlen : C.reverse.length = C.length := List.length_reverse
  rw [List.length_append] at len
  have n' : (A ++ C.reverse).Nodup := by simpa [List.nodup_append] using nd
  have cv : ∀ x ∈ A ++ C.reverse, ∃ h ∈ B, x ∈ F h := by simpa using cov
  have sz : ∀ h ∈ B, h ∉ A ++ C.reverse ∧ 3 ≤ (F h).card ∧
      F h ⊆ (A ++ C.reverse).toFinset := by simpa using size
  have c' : C.reverse.IsChain R := List.isChain_reverse.mpr (cc.imp fun _ _ h => sym _ _ h)
  rcases bridge short sym n' ah (List.head?_reverse.trans ct) ac c' cv sz link ab
      (bound_reverse sym cb) (puncture unit short sym n le_rfl)
      (by omega) (by omega) (by omega) (by omega) with f|g
  · simpa only [List.mem_reverse] using f
  obtain ⟨Q,d,s,t,c,m,l⟩ := g
  have b := bound Q d (by rw [List.head?_append,ah,s]; rfl)
    (by rw [List.getLast?_append,ct,t]; rfl) c (by simpa using m)
  rw [List.length_append] at b
  omega

set_option maxHeartbeats 1600000 in
/-- In a least counterexample, the common positions of all longest
paths are independent by contraction. The first hypothesis would make
them a nonempty served set. Apply the R3 gain lemma to the actual graph. -/
lemma core [Fintype V] (rigidity : H1) (unit : H2) {n : ℕ} (short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length)
    {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    (ln : L.length = n) (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (cov : ∀ x ∈ L, ∃ h ∈ B, x ∈ F h)
    (size : ∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset)
    (priv : ∀ h ∈ B, ∃ x ∈ F h, ∀ g ∈ B, x ∈ F g → g = h)
    (tight : ∀ h ∈ B, ∀ g ∈ B, h ≠ g → ∀ x ∈ F h, x ∈ F g → (F h).card = 3) :
    ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧
      Q.IsChain (fun x y => ((x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail) ∨
      (x ∈ B ∧ y ∈ F x) ∨ (y ∈ B ∧ x ∈ F y)) ∧ L.length < Q.length := by
  let E := fun x y => (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail
  let R := fun x y => E x y ∨ (x ∈ B ∧ y ∈ F x) ∨ (y ∈ B ∧ x ∈ F y)
  let path := fun Q : List V =>
    Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧ Q.IsChain R
  let K := {x | x ∈ L ∧ ∀ Q, path Q → Q.length = L.length → x ∈ Q}
  have sym : ∀ x y, R x y → R y x := by
    intro x y h
    unfold R E at h ⊢
    tauto
  have link : ∀ h ∈ B, ∀ x ∈ F h, R x h := fun h i _ m => Or.inr (Or.inr ⟨i,m⟩)
  have sp : L.IsChain R := chain_edges.mpr fun _ _ e => Or.inl (Or.inl e)
  have out : ∀ h ∈ B, h ∉ L := fun h m => (size h m).1
  by_contra contrary
  have best : ∀ Q, path Q → Q.length ≤ L.length := by
    rintro Q ⟨d,q,r,c⟩
    exact le_of_not_gt fun z => contrary ⟨Q,d,q,r,c,z⟩
  have bound : ∀ Q : List V, Q.Nodup → Q.head? = L.head? → Q.getLast? = L.getLast? →
      Q.IsChain R → (∀ x ∈ Q, x ∈ L ∨ x ∈ B) → Q.length ≤ L.length :=
    fun Q d a b c _ => best Q ⟨d,a.trans ls,b.trans lt,c⟩
  have avoid {x y : V} (e : (x,y) ∈ L.zip L.tail) (mx : x ∈ K) (my : y ∈ K) : False := by
    obtain ⟨Q,d,a,b,c,k,m⟩ := flex_edge short sym ln nd ls lt sp cov size link
      (fun Q d a b c => best Q ⟨d,a,b,c⟩) e
    have ok : path Q := ⟨d,a,b,c⟩
    exact m.elim (fun f => f (mx.2 Q ok k)) (fun f => f (my.2 Q ok k))
  have indep : ∀ x ∈ K, ∀ y ∈ K, ¬E x y := fun _ mx _ my e =>
    e.elim (fun f => avoid f mx my) (fun f => avoid f my mx)
  have serve : ∀ x ∈ K, ∀ y, E x y → ∃ h ∈ B, y ∈ F h ∧ ∃ z ∈ K, z ∈ F h := by
    refine rigidity V L s t B F nd ls lt cov size priv tight ?_ ?_ best indep
    · intro M i ne sm
      exact exposed short sym (sm.trans_eq ln) (i.nodup nd) (infix_chain i sp)
        (fun h m j => out h m (i.subset j)) link (bound_part nd sp out bound i) ne
    · intro A C e al cl
      subst L
      exact robust unit short sym nd sp cov size link bound ln al cl
  have ir (x : V) (r : R x x) : False := by
    rcases r with e|g|g
    · exact no_twin nd x (e.elim id id)
    · exact out x g.1 (List.mem_toFinset.mp ((size x g.1).2.2 g.2))
    · exact out x g.1 (List.mem_toFinset.mp ((size x g.1).2.2 g.2))
  let G : SimpleGraph V := ⟨R,⟨sym⟩,⟨ir⟩⟩
  obtain ⟨P,eq⟩ := spell (G:=G) L sp ls lt
  have pp : P.IsPath := (SimpleGraph.Walk.isPath_def P).mpr (eq.symm ▸ nd)
  have long : 0 < P.length := by
    obtain ⟨h,m,_⟩ := cov s (List.mem_of_head? ls)
    have k := (size h m).2.1.trans (card_le_card (size h m).2.2)
    rw [List.toFinset_card_of_nodup nd,← eq,SimpleGraph.Walk.length_support] at k
    omega
  have nK : K.Nonempty :=
    ⟨s,List.mem_of_head? ls,fun _ m _ => List.mem_of_head? m.2.1⟩
  obtain ⟨Q,qp,big⟩ := closed_gain P pp long K nK (fun _ h => eq.symm ▸ h.1) (by
    intro x k y e
    rw [consecutive,eq] at e
    obtain ⟨h,m,g,z,j,f⟩ := serve x k y e
    exact ⟨fun l => indep x k y l e,h,by rw [eq]; exact out h m,
      link h m y g,z,j,sym z h (link h m z f)⟩)
  have sh : Q.support.head? = some s := by
    rw [List.head?_eq_some_head Q.support_ne_nil,SimpleGraph.Walk.head_support]
  have st : Q.support.getLast? = some t := by
    rw [List.getLast?_eq_some_getLast Q.support_ne_nil,SimpleGraph.Walk.getLast_support]
  have bd := best Q.support ⟨qp.support_nodup,sh,st,Q.isChain_adj_support⟩
  rw [← eq,SimpleGraph.Walk.length_support,SimpleGraph.Walk.length_support] at bd
  omega

set_option maxHeartbeats 1000000 in
/-- The inductive claim allows arbitrary covering rows. Thin only at
the current length, so smaller auxiliary covers need no private points,
escape condition or marking. -/
lemma unmarked [Fintype V] (rigidity : H1) (unit : H2) :
    ∀ (n : ℕ) (L : List V) (s t : V) (A : Finset V) (D : V → Finset V),
      L.length = n → L.Nodup → L.head? = some s → L.getLast? = some t →
      (∀ x ∈ L, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ L ∧ 3 ≤ (D h).card ∧ D h ⊆ L.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧
        Q.IsChain (fun x y => ((x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        L.length < Q.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L s t A D ln nd ls lt cov size
    have short : ∀ (M : List V) (a b : V) (A : Finset V) (D : V → Finset V),
      M.length < n → M.Nodup → M.head? = some a → M.getLast? = some b →
      (∀ x ∈ M, ∃ h ∈ A, x ∈ D h) →
      (∀ h ∈ A, h ∉ M ∧ 3 ≤ (D h).card ∧ D h ⊆ M.toFinset) →
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
        Q.IsChain (fun x y => ((x,y) ∈ M.zip M.tail ∨ (y,x) ∈ M.zip M.tail) ∨
          (x ∈ A ∧ y ∈ D x) ∨ (y ∈ A ∧ x ∈ D y)) ∧
        M.length < Q.length :=
      fun M a b I F e => ih M.length e M a b I F rfl
    have ca : L.toFinset ⊆ A.biUnion D := by
      intro x m
      exact mem_biUnion.mpr (cov x (List.mem_toFinset.mp m))
    obtain ⟨B,sub,F,cb,trim,priv,tight⟩ := thin L.toFinset A D
      (fun h m => (size h m).2.1) ca
    have cv : ∀ x ∈ L, ∃ h ∈ B, x ∈ F h :=
      fun _ m => mem_biUnion.mp (cb (List.mem_toFinset.mpr m))
    have sz : ∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset := by
      intro h i
      obtain ⟨m,u⟩ := trim h i
      exact ⟨(size h (sub i)).1,u,m.trans (size h (sub i)).2.2⟩
    obtain ⟨Q,d,a,b,c,k⟩ := core rigidity unit short ln nd ls lt cv sz priv tight
    refine ⟨Q,d,a,b,?_,k⟩
    apply c.imp
    rintro x y (r|⟨i,f⟩|⟨i,f⟩)
    · exact Or.inl r
    · exact Or.inr (Or.inl ⟨sub i,(trim x i).1 f⟩)
    · exact Or.inr (Or.inr ⟨sub i,(trim y i).1 f⟩)

end Lists

theorem main : H1 → H2 → OMA.R_mo_251558_R3_H2_R1.H2 := by
  intro rigidity unit V _ _ L s t B _ F E nd ls lt cov size _ _ _ _ _ _ _ _ _
  obtain ⟨Q,d,qs,qt,c,k⟩ := unmarked rigidity unit L.length L s t B F rfl nd ls lt cov size
  have out : ∀ h ∈ B, h ∉ L := fun h i => (size h i).1
  have sub : ∀ h ∈ B, ∀ x ∈ F h, x ∈ L :=
    fun h i _ m => List.mem_toFinset.mp ((size h i).2.2 m)
  obtain ⟨W,J,f,wn,ws,wt,wm,jm,tj,inj,fb,wc,len,_,_⟩ :=
    compress L B F out sub t (List.mem_of_getLast? lt) Q s (List.mem_of_head? ls) qs qt d c
  exact ⟨W,J,f,wn,ws,wt,wm,jm,tj,inj,fb,wc,len.symm ▸ k⟩

end OMA.R_mo_251558_R3_H2_R1_H2_R1

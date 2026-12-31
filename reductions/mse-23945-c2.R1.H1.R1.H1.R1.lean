import OMAReductions.R_mse_23945_c2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Two leaf cards at a cubic triangle

The local parameter of an exit is the number of degree two vertices before
the first branch. A marked leaf in a card measures this number, with an
offset of three on the opposite exit. We use the actual bijection of the
deck, including cards with two leaves.
-/

namespace OMA.R_mse_23945_c2_R1_H1_R1_H1_R1

open OMA.S_mse_23945_c2
open OMA.R_mse_23945_c2_R1
open scoped Classical
open Finset

/-- Higher support degree, with the small overlap and orbit obstructions. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
  ∀ G H : SimpleGraph V, ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
    G.Connected → H.Connected →
    let E := G.Adj
    let d := fun i => (G.neighborSet i).ncard
    ∀ u x y, (∀ i, E u i ↔ i = x) → x ≠ y → y ≠ u →
    (∀ i ≠ u, 2 ≤ ((univ.erase u).filter (E i)).card) →
    (G.induce (↑((univ.erase u).erase x) : Set V)).Connected →
    Fintype.card V + d x < G.edgeSet.ncard + 2 →
    d y + 1 = d x →
    (∃ e : V ≃ V, (∀ i ≠ u, ∀ j ≠ u, E i j ↔ H.Adj (e i) (e j)) ∧
      (∀ i, H.Adj (e u) (e i) ↔ i = y)) →
    (let R := fun f : V ≃ V => f u = u ∧ f x = y ∧
        ∀ i ≠ u, i ≠ x → ∀ j ≠ u, j ≠ x → (E i j ↔ E (f i) (f j))
     (∃ f, R f) ∧ ∀ f, R f → ∃ i ≠ u, (∀ n : ℕ, (⇑f)^[n] y ≠ i) ∧
       ¬ (E x i ↔ E x (f (f i)))) →
    (∀ v, ∃ i w, E v i ∧ w ≠ v ∧ ¬ E v w ∧ d w + 1 = d i) →
    (∀ v, (∀ i, E v i → d i = 2) →
      ∃ i, E v i ∧ ∀ j, E i j → j ≠ v → ¬ E v j → 2 ≤ d j → d j = d x) →
    (let S := (univ.erase u).erase x
     ∀ z ∈ S, ∃ D ⊆ S.erase z, (G.induce (↑D : Set V)).Connected ∧ S.card ≤ 3 * D.card) →
    (∀ i ≠ x, ¬ ∀ j, E i j ↔ E x j ∧ j ≠ u) →
    2 * (univ.filter fun i => E x i ∧ E y i).card < d x + 2 →
    3 * d x < 2 * Fintype.card V + 3 → 4 ≤ d x →
    Nonempty (G ≃g H)

/-- Cubic support with a cut vertex in the leaf card. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
  ∀ G H : SimpleGraph V, ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
    G.Connected → H.Connected →
    let E := G.Adj
    let d := fun i => (G.neighborSet i).ncard
    ∀ u x y, (∀ i, E u i ↔ i = x) → x ≠ y → y ≠ u →
    (∀ i ≠ u, 2 ≤ ((univ.erase u).filter (E i)).card) →
    (G.induce (↑((univ.erase u).erase x) : Set V)).Connected →
    Fintype.card V + d x < G.edgeSet.ncard + 2 →
    d y + 1 = d x →
    (∃ e : V ≃ V, (∀ i ≠ u, ∀ j ≠ u, E i j ↔ H.Adj (e i) (e j)) ∧
      (∀ i, H.Adj (e u) (e i) ↔ i = y)) →
    (let R := fun f : V ≃ V => f u = u ∧ f x = y ∧
        ∀ i ≠ u, i ≠ x → ∀ j ≠ u, j ≠ x → (E i j ↔ E (f i) (f j))
     (∃ f, R f) ∧ ∀ f, R f → ∃ i ≠ u, (∀ n : ℕ, (⇑f)^[n] y ≠ i) ∧
       ¬ (E x i ↔ E x (f (f i)))) →
    (∀ v, ∃ i w, E v i ∧ w ≠ v ∧ ¬ E v w ∧ d w + 1 = d i) →
    (∀ v, (∀ i, E v i → d i = 2) →
      ∃ i, E v i ∧ ∀ j, E i j → j ≠ v → ¬ E v j → 2 ≤ d j → d j = d x) →
    (let S := (univ.erase u).erase x
     ∀ z ∈ S, ∃ D ⊆ S.erase z, (G.induce (↑D : Set V)).Connected ∧ S.card ≤ 3 * D.card) →
    (∀ i ≠ x, ¬ ∀ j, E i j ↔ E x j ∧ j ≠ u) →
    2 * (univ.filter fun i => E x i ∧ E y i).card < d x + 2 →
    d x = 3 → Nat.card (G.induce {i | i ≠ x ∧ ¬ E x i}).ConnectedComponent ≤ 2 →
    (∃ v ≠ u, ¬ (G.induce {i | i ≠ u ∧ i ≠ v}).Connected) →
    Nonempty (G ≃g H)

/-- In the two-connected case one exit is short and neither has length two.
The witnesses below describe only the first three exterior vertices. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
  ∀ G H : SimpleGraph V, ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
    G.Connected → H.Connected →
    let E := G.Adj
    let d := fun i => (G.neighborSet i).ncard
    ∀ u x y, (∀ i, E u i ↔ i = x) → x ≠ y → y ≠ u →
    (∀ i ≠ u, 2 ≤ ((univ.erase u).filter (E i)).card) →
    (G.induce (↑((univ.erase u).erase x) : Set V)).Connected →
    Fintype.card V + d x < G.edgeSet.ncard + 2 →
    d y + 1 = d x →
    (∃ e : V ≃ V, (∀ i ≠ u, ∀ j ≠ u, E i j ↔ H.Adj (e i) (e j)) ∧
      (∀ i, H.Adj (e u) (e i) ↔ i = y)) →
    (let R := fun f : V ≃ V => f u = u ∧ f x = y ∧
        ∀ i ≠ u, i ≠ x → ∀ j ≠ u, j ≠ x → (E i j ↔ E (f i) (f j))
     (∃ f, R f) ∧ ∀ f, R f → ∃ i ≠ u, (∀ n : ℕ, (⇑f)^[n] y ≠ i) ∧
       ¬ (E x i ↔ E x (f (f i)))) →
    (∀ v, ∃ i w, E v i ∧ w ≠ v ∧ ¬ E v w ∧ d w + 1 = d i) →
    (∀ v, (∀ i, E v i → d i = 2) →
      ∃ i, E v i ∧ ∀ j, E i j → j ≠ v → ¬ E v j → 2 ≤ d j → d j = d x) →
    d x = 3 → (∀ v ≠ u, (G.induce {i | i ≠ u ∧ i ≠ v}).Connected) →
    (G.induce {i | i ≠ x ∧ ¬ E x i}).Connected →
    (∀ a ≠ u, ∀ b ≠ u, a ≠ b → E x a → E x b → d a = 3 ∧ E a b) →
    (let T := fun i => i ≠ x ∧ ¬ E x i
     let A := fun a z => a ≠ u ∧ E x a ∧ T z ∧ E a z
     (∃ a z, A a z ∧ (3 ≤ d z ∨ ∃ r, T r ∧ E z r ∧ 3 ≤ d r)) ∧
     ¬ ∃ a z r s, A a z ∧ d z = 2 ∧ T r ∧ E z r ∧ d r = 2 ∧
        T s ∧ E r s ∧ s ≠ z ∧ 3 ≤ d s) →
    Nonempty (G ≃g H)

noncomputable section

variable {V : Type} [Fintype V] {G K : SimpleGraph V}
variable {u x y a b z w i j : V}

private def deg (G : SimpleGraph V) (i : V) := (G.neighborSet i).ncard
private def num (G : SimpleGraph V) (a i : V) :=
  ((univ.erase a).filter (G.Adj i)).card

private lemma total (G : SimpleGraph V) (i : V) :
    (univ.filter (G.Adj i)).card = deg G i := by
  have he : (↑(univ.filter (G.Adj i)) : Set V) = G.neighborSet i := by
    ext j
    simp
  unfold deg
  rw [← he, Set.ncard_coe_finset]

private lemma drop_eq (G : SimpleGraph V) (a i : V) :
    num G a i + (if G.Adj i a then 1 else 0) = deg G i := by
  have he : (univ.erase a).filter (G.Adj i) = (univ.filter (G.Adj i)).erase a := by
    ext j
    simp
  rw [num, he, ← total]
  split
  · exact card_erase_add_one (by simp [*])
  · rw [erase_eq_of_notMem (by simp [*]), Nat.add_zero]

private lemma hit (h : G.Adj i a) : num G a i + 1 = deg G i := by
  simpa only [if_pos h] using drop_eq G a i

private lemma miss (h : ¬ G.Adj i a) : num G a i = deg G i := by
  simpa only [if_neg h, Nat.add_zero] using drop_eq G a i

private lemma pair_of_two (h : num G u x = 2) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ G.Adj x a ∧ G.Adj x b ∧
      ∀ i, i ≠ u → G.Adj x i → i = a ∨ i = b := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp h
  have hh (i) : i ≠ u ∧ G.Adj x i ↔ i = a ∨ i = b := by
    simpa using Finset.ext_iff.mp he i
  exact ⟨a,b,hab, ((hh a).mpr (.inl rfl)).1, ((hh b).mpr (.inr rfl)).1,
    ((hh a).mpr (.inl rfl)).2, ((hh b).mpr (.inr rfl)).2,
    fun i hi hxi => (hh i).mp ⟨hi,hxi⟩⟩

private lemma last_nbr (h : deg G i = 3) (ha : G.Adj i a) (hb : G.Adj i b)
    (hab : a ≠ b) : ∃ z, z ≠ a ∧ z ≠ b ∧ G.Adj i z ∧
      ∀ j, G.Adj i j → j = a ∨ j = b ∨ j = z := by
  have hd := hit ha
  obtain ⟨p,q,hpq,hpa,hqa,hip,hiq,hh⟩ := pair_of_two (G := G) (u := a) (x := i) (by omega)
  rcases hh b hab.symm hb with rfl | rfl
  · refine ⟨q, hqa, hpq.symm, hiq, ?_⟩
    · intro j hj
      by_cases he : j = a
      · exact .inl he
      exact .inr (hh j he hj)
  · refine ⟨p, hpa, hpq, hip, ?_⟩
    · intro j hj
      by_cases he : j = a
      · exact .inl he
      exact .inr (hh j he hj).symm

private structure CardMap (G K : SimpleGraph V) (a b : V) (f : V ≃ V) : Prop where
  atHole : f a = b
  adj : ∀ i, i ≠ a → ∀ j, j ≠ a → (G.Adj i j ↔ K.Adj (f i) (f j))

variable {f : V ≃ V}

omit [Fintype V] in
private lemma CardMap.away (h : CardMap G K a b f) (hi : i ≠ a) : f i ≠ b :=
  fun e => hi (f.injective (e.trans h.atHole.symm))

private lemma CardMap.num_eq (h : CardMap G K a b f) (hi : i ≠ a) :
    num G a i = num K b (f i) := by
  apply Finset.card_equiv f
  intro j
  simp only [mem_filter, mem_erase, mem_univ, and_true, ← h.atHole, ne_eq, f.injective.eq_iff]
  exact and_congr_right fun hj => h.adj _ hi _ hj

omit [Fintype V] in
private lemma CardMap.rev (h : CardMap G K a b f) : CardMap K G b a f.symm := by
  have e := f.symm_apply_eq.mpr h.atHole.symm
  refine ⟨e, ?_⟩
  intro i hi j hj
  have hi' : f.symm i ≠ a := fun t => hi (f.symm.injective (t.trans e.symm))
  have hj' : f.symm j ≠ a := fun t => hj (f.symm.injective (t.trans e.symm))
  simpa using (h.adj _ hi' _ hj').symm

omit [Fintype V] in
private lemma deck_maps {H : SimpleGraph V} (hd : SameDeck G H) (e : V ≃ V) :
    ∃ σ : V ≃ V, ∀ v, ∃ g, CardMap G (H.comap e) v (σ v) g := by
  obtain ⟨σ,h⟩ := hd
  refine ⟨σ.trans e.symm, ?_⟩
  intro v
  obtain ⟨p⟩ := h v
  let F := fun x => if h : x = v then σ v else (p ⟨x,h⟩).val
  let I := fun x => if h : x = σ v then v else (p.symm ⟨x,h⟩).val
  have hl : Function.LeftInverse I F := by
    intro i
    by_cases hi : i = v
    · simp [F,I,hi]
    have hh : (p ⟨i,hi⟩).val ≠ σ v := (p ⟨i,hi⟩).property
    simp [I,F,hi,hh]
  have hr : Function.RightInverse I F := by
    intro i
    by_cases hi : i = σ v
    · simp [F,I,hi]
    have hh : (p.symm ⟨i,hi⟩).val ≠ v := (p.symm ⟨i,hi⟩).property
    simp [I,F,hi,hh]
  let g : V ≃ V := ⟨F,I,hl,hr⟩
  refine ⟨g.trans e.symm, congrArg e.symm (show F v = σ v by simp [F]), ?_⟩
  intro i hi j hj
  change G.Adj i j ↔ H.Adj (e (e.symm (F i))) (e (e.symm (F j)))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  simp only [F, dif_neg hi, dif_neg hj]
  exact (p.map_rel_iff (a := ⟨i,hi⟩) (b := ⟨j,hj⟩)).symm


private structure Base (G : SimpleGraph V) (u x : V) : Prop where
  leaf : ∀ i, G.Adj u i ↔ i = x
  low : ∀ i ≠ u, 2 ≤ num G u i
  dx : deg G x = 3
  two : ∀ v ≠ u, (G.induce {i | i ≠ u ∧ i ≠ v}).Connected
  wide : 2 * Fintype.card V + 3 < ∑ i, deg G i

private lemma Base.ux (h : Base G u x) : G.Adj u x := (h.leaf x).mpr rfl

private lemma Base.du (h : Base G u x) : deg G u = 1 := by
  rw [← total]
  have e : univ.filter (G.Adj u) = {x} := by ext i; simp [h.leaf]
  rw [e,card_singleton]

private lemma Base.off (h : Base G u x) (hi : i ≠ x) : num G u i = deg G i :=
  miss fun hiu => hi ((h.leaf i).mp hiu.symm)

private lemma Base.minD (h : Base G u x) (hi : i ≠ u) : 2 ≤ deg G i := by
  have := h.low i hi
  have := drop_eq G u i
  omega

private lemma Base.nbr (h : Base G u x) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ G.Adj x a ∧ G.Adj x b ∧
      ∀ i, i ≠ u → G.Adj x i → i = a ∨ i = b := by
  apply pair_of_two
  have := hit h.ux.symm
  have := h.dx
  omega

private structure Tri (G : SimpleGraph V) (u x a b : V) : Prop extends Base G u x where
  au : a ≠ u
  bu : b ≠ u
  xa : G.Adj x a
  xb : G.Adj x b
  ab : G.Adj a b
  da : deg G a = 3
  db : deg G b = 3
  coverNbr : ∀ i, i ≠ u → G.Adj x i → i = a ∨ i = b

private lemma Tri.flip (t : Tri G u x a b) : Tri G u x b a :=
  ⟨t.toBase,t.bu,t.au,t.xb,t.xa,t.ab.symm,t.db,t.da,fun i hi h => (t.coverNbr i hi h).symm⟩

private def Out (G : SimpleGraph V) (x i : V) := i ≠ x ∧ ¬ G.Adj x i

private lemma Tri.out (t : Tri G u x a b) :
    Out G x i ↔ i ≠ u ∧ i ≠ x ∧ i ≠ a ∧ i ≠ b := by
  constructor
  · rintro ⟨hi,hn⟩
    exact ⟨fun e => hn (e.symm ▸ t.ux.symm), hi, fun e => hn (e.symm ▸ t.xa),
      fun e => hn (e.symm ▸ t.xb)⟩
  · rintro ⟨hu,hx,ha,hb⟩
    exact ⟨hx,fun he => (t.coverNbr i hu he).elim ha hb⟩

private structure Arm (G : SimpleGraph V) (u x a b z : V) : Prop extends Tri G u x a b where
  oz : Out G x z
  az : G.Adj a z
  side : ∀ i, G.Adj a i → i = x ∨ i = b ∨ i = z

private lemma Tri.exit (t : Tri G u x a b) : ∃ z, Arm G u x a b z := by
  obtain ⟨z,hx,hb,ha,ho⟩ := last_nbr t.da t.xa.symm t.ab t.xb.ne
  have hu : z ≠ u := by
    intro e
    subst z
    exact t.xa.ne' ((t.leaf a).mp ha.symm)
  exact ⟨z,t,(t.out).mpr ⟨hu,hx,ha.ne',hb⟩,ha,ho⟩

private lemma Arm.unique (t : Arm G u x a b z) (hi : Out G x i) (ha : G.Adj a i) :
    i = z :=
  ((t.side i ha).resolve_left hi.1).resolve_left ((t.toTri.out.mp hi).2.2.2)

private lemma Base.pull {H : SimpleGraph V} (h : Base G u x)
    (hn : 5 ≤ Fintype.card V) (hd : SameDeck G H) (e : V ≃ V)
    (core : ∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ H.Adj (e i) (e j))
    (hy : ∀ i, H.Adj (e u) (e i) ↔ i = y) (hyu : y ≠ u) (hxy : x ≠ y)
    (dy : deg G y + 1 = deg G x) : Base (H.comap e) u y := by
  let K := H.comap e
  have del : CardMap G K u u (Equiv.refl V) := ⟨rfl,core⟩
  have me (i) (hi : i ≠ u) : num G u i = num K u i := del.num_eq hi
  refine ⟨hy,fun i hi => (h.low i hi).trans_eq (me i hi),?_,?_,?_⟩
  · have hku : K.Adj u y := (hy y).mpr rfl
    have hk := hit hku.symm
    rw [← me y hyu,h.off hxy.symm] at hk
    exact hk.symm.trans (dy.trans h.dx)
  · intro v hv
    have he : G.induce {i | i ≠ u ∧ i ≠ v} = K.induce {i | i ≠ u ∧ i ≠ v} := by
      ext i j
      exact core i.val i.property.1 j.val j.property.1
    rw [← show G.induce {i | i ≠ u ∧ i ≠ v} = (H.comap e).induce {i | i ≠ u ∧ i ≠ v} from he]
    exact h.two v hv
  · obtain ⟨σ,hs⟩ := hd
    have he : (∑ i, deg G i) = ∑ i, deg K i := by
      apply Fintype.sum_equiv (σ.trans e.symm)
      intro i
      have he' : deg K (e.symm (σ i)) = deg H (σ i) := by
        rw [← total,← total]
        apply Finset.card_equiv e
        intro j
        simp [K]
      exact (deg_eq (by omega) σ hs i).trans he'.symm
    exact h.wide.trans_eq he

/- A forward invariant of a finite permutation is also backward invariant. -/
private lemma reflect {α : Type} [Finite α] (p : α → Prop) (g : α ≃ α)
    (step : ∀ i, p i → p (g i)) (i : α) (hi : p (g i)) : p i := by
  let F : Subtype p → Subtype p := fun j => ⟨g j,step j j.property⟩
  have inj : Function.Injective F := fun _ _ e => Subtype.ext (g.injective (congrArg Subtype.val e))
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj ⟨g i,hi⟩
  have e : j.val = i := g.injective (congrArg Subtype.val hj)
  exact e ▸ j.property

private lemma Tri.transfer (t : Tri G u x a b) (k : Base K u y)
    (core : ∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ K.Adj i j)
    (hf : CardMap G K x y f) (fu : f u = u) :
    ∃ c d, Tri K u y c d := by
  have same (i) (hi : i ≠ u) : num G u i = num K u i :=
    (show CardMap G K u u (Equiv.refl V) from ⟨rfl,core⟩).num_eq hi
  have big (n : ℕ) (hn : 4 ≤ n) (i) (hi : i ≠ u) (hx : i ≠ x) (hh : n ≤ num G u i) :
      n ≤ num G x i := by
    rw [t.off hx] at hh
    by_cases he : G.Adj i x
    · rcases t.coverNbr i hi he.symm with rfl | rfl
      · have := t.da
        omega
      · have := t.db
        omega
    rwa [miss he]
  have stable (n : ℕ) (hn : 4 ≤ n) (i) (hp : i ≠ u ∧ n ≤ num G u i) : f i ≠ u ∧ n ≤ num G u (f i) := by
    have hd := hp.2
    have hx : i ≠ x := by
      intro he
      subst i
      have := hit t.ux.symm
      have := t.dx
      omega
    have hfu : f i ≠ u := fun e => hp.1 (f.injective (e.trans fu.symm))
    have hh := big n hn i hp.1 hx hp.2
    rw [hf.num_eq hx] at hh
    rw [same _ hfu,k.off (hf.away hx)]
    exact ⟨hfu,by have := drop_eq K y (f i); omega⟩
  have degree (c) (hc : c ≠ u) (ha : K.Adj y c) : deg K c = 3 := by
    obtain ⟨i,rfl⟩ := f.surjective c
    have hx : i ≠ x := fun e => ha.ne' ((congrArg f e).trans hf.atHole)
    have hu : i ≠ u := fun e => hc ((congrArg f e).trans fu)
    have lo : 2 ≤ num G x i := by
      by_cases h : G.Adj i x
      · have hd : deg G i = 3 := (t.coverNbr i hu h.symm).elim
          (fun e => e.symm ▸ t.da) (fun e => e.symm ▸ t.db)
        have := hit h
        omega
      rw [miss h]
      exact t.toBase.minD hu
    have h := hit ha.symm
    rw [← hf.num_eq hx] at h
    by_contra bad
    have hn : 4 ≤ deg K (f i) := by omega
    have hh : deg K (f i) ≤ num G u (f i) := by
      rw [same _ hc,k.off ha.ne']
    have hp := reflect (fun j => j ≠ u ∧ deg K (f i) ≤ num G u j) f
      (stable _ hn) i ⟨hc,hh⟩
    have hh' := big _ hn i hu hx hp.2
    omega
  obtain ⟨c,d,hcd,hc,hd,hyc,hyd,coverNbr⟩ := k.nbr
  refine ⟨c,d,k,hc,hd,hyc,hyd,?_,degree c hc hyc,degree d hd hyd,coverNbr⟩
  by_contra no
  let P : V × V × V → Prop := fun r =>
    r.1 ≠ u ∧ r.2.1 ≠ u ∧ r.2.2 ≠ u ∧
    G.Adj r.1 r.2.1 ∧ G.Adj r.1 r.2.2 ∧ G.Adj r.2.1 r.2.2
  have avoid (i j l) (hi : i ≠ u) (hj : j ≠ u) (hl : l ≠ u)
      (ij : G.Adj i j) (il : G.Adj i l) (jl : G.Adj j l) : i ≠ y := by
    intro e
    subst i
    have h := (core _ hj _ hl).mp jl
    rcases coverNbr _ hj ((core _ hi _ hj).mp ij) with rfl | rfl <;>
      rcases coverNbr _ hl ((core _ hi _ hl).mp il) with rfl | rfl
    · exact h.ne rfl
    · exact no h
    · exact no h.symm
    · exact h.ne rfl
  have inv (i) (hi : i ≠ u) : f.symm i ≠ u :=
    fun e => hi ((f.symm_apply_eq.mp e).trans fu)
  let g := f.symm.prodCongr (f.symm.prodCongr f.symm)
  have step (r) (hr : P r) : P (g r) := by
    rcases r with ⟨i,j,l⟩
    obtain ⟨hi,hj,hl,ij,il,jl⟩ := hr
    have iy := avoid _ _ _ hi hj hl ij il jl
    have jy := avoid _ _ _ hj hi hl ij.symm jl il
    have ly := avoid _ _ _ hl hi hj il.symm jl.symm ij
    exact ⟨inv i hi,inv j hj,inv l hl,
      (hf.rev.adj _ iy _ jy).mp ((core _ hi _ hj).mp ij),
      (hf.rev.adj _ iy _ ly).mp ((core _ hi _ hl).mp il),
      (hf.rev.adj _ jy _ ly).mp ((core _ hj _ hl).mp jl)⟩
  have hp : P (f x,f a,f b) := by
    apply reflect P g step
    change P (f.symm (f x),f.symm (f a),f.symm (f b))
    simpa only [Equiv.symm_apply_apply] using
      (show P (x,a,b) from ⟨t.ux.ne',t.au,t.bu,t.xa,t.xb,t.ab⟩)
  rw [hf.atHole] at hp
  exact avoid _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 rfl


/- A directed run ends at its first branch. The index counts vertices
of degree two, excluding the incoming vertex and the final branch. -/
private inductive Run (G : SimpleGraph V) (P : V → Prop) (D : V → ℕ) :
    V → V → ℕ → Prop
  | stop {p q} : P q → 3 ≤ D q → Run G P D p q 0
  | step {p q r n} : P q → D q = 2 → G.Adj q r → r ≠ p →
      Run G P D q r n → Run G P D p q (n+1)

private def Line (G : SimpleGraph V) (x a z : V) (n : ℕ) : Prop :=
  (n = 0 ∧ 3 ≤ deg G z) ∨
  ∃ r m, n = m + 1 ∧ deg G z = 2 ∧ G.Adj z r ∧ r ≠ a ∧
    Run G (fun i => Out G x i ∧ i ≠ z) (deg G) z r m

private lemma Tri.branch (t : Tri G u x a b) : ∃ i, Out G x i ∧ 3 ≤ deg G i := by
  by_contra! h
  have he (i) : deg G i ≤ 2 + (if i = x then 1 else 0) +
      (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
    by_cases hx : i = x
    · rw [if_pos hx,hx,t.dx]
      omega
    by_cases ha : i = a
    · rw [if_pos ha,ha,t.da]
      omega
    by_cases hb : i = b
    · rw [if_pos hb,hb,t.db]
      omega
    by_cases hu : i = u
    · rw [hu,t.du]
      omega
    have := h i (t.out.mpr ⟨hu,hx,ha,hb⟩)
    omega
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_ite_eq',mem_univ,
    if_true] at hs
  have := t.wide
  omega

/- After a is removed, the remaining side of the triangle is a dead end.
Close a reachable exterior set under that dead end to use connectivity. -/
private lemma Arm.route (t : Arm G u x a b z) (hi : Out G x i) :
    (G.induce {j | Out G x j}).Reachable ⟨z,t.oz⟩ ⟨i,hi⟩ := by
  obtain ⟨w,r⟩ := t.toTri.flip.exit
  let T := {j | Out G x j}
  let A := fun j => ∃ hj : Out G x j,
    (G.induce T).Reachable ⟨z,t.oz⟩ ⟨j,hj⟩
  let P := fun j => A j ∨ ((j = x ∨ j = b) ∧ A w)
  have stay (j) (pj : P j) (l) (lu : l ≠ u) (la : l ≠ a) (e : G.Adj j l) : P l := by
    rcases pj with ⟨oj,hj⟩ | ⟨hj,hw⟩
    · have lx : l ≠ x := fun he => oj.2 (he ▸ e.symm)
      by_cases lb : l = b
      · subst l
        have eq := r.unique oj e.symm
        exact .inr ⟨.inr rfl,eq ▸ (show A j from ⟨oj,hj⟩)⟩
      have ol := t.toTri.out.mpr ⟨lu,lx,la,lb⟩
      exact .inl ⟨ol,hj.trans (SimpleGraph.Adj.reachable
        (show (G.induce T).Adj ⟨j,oj⟩ ⟨l,ol⟩ from e))⟩
    · rcases hj with rfl | rfl
      · exact .inr ⟨.inr ((t.coverNbr _ lu e).resolve_left la),hw⟩
      rcases r.side l e with h | h | h
      · exact .inr ⟨.inl h,hw⟩
      · exact (la h).elim
      · exact .inl (h.symm ▸ hw)
  let S := {j | j ≠ u ∧ j ≠ a}
  have oz := t.toTri.out.mp t.oz
  have oi := t.toTri.out.mp hi
  let Z : S := ⟨z,oz.1,oz.2.2.1⟩
  let I : S := ⟨i,oi.1,oi.2.2.1⟩
  have hp : P i := by
    by_contra bad
    obtain ⟨p⟩ := (t.two a t.au).preconnected Z I
    obtain ⟨j,hj,l,hl,e⟩ := PartialTwoTree.walk_crosses_set
      {v : S | P v.val} p (show P z from .inl ⟨t.oz,.rfl⟩) bad
    exact hl (stay _ hj _ l.property.1 l.property.2 e)
  rcases hp with ⟨_,h⟩ | ⟨h,_⟩
  · exact h
  · exact (h.elim oi.2.1 oi.2.2.2).elim

omit [Fintype V] in
private lemma walk_run {T : Set V} {v l : T} (p : (G.induce T).Walk v l)
    (hp : p.IsPath) (hl : 3 ≤ deg G l.val) (P : V → Prop)
    (ok : ∀ i ∈ p.support, P i.val ∧ 2 ≤ deg G i.val)
    (j : V) (hj : ∀ i ∈ p.support, i.val ≠ j) :
    ∃ n, Run G P (deg G) j v.val n := by
  induction p generalizing j with
  | nil => exact ⟨0,.stop (ok _ (by simp)).1 hl⟩
  | @cons v w l h p ih =>
    obtain ⟨hv,dv⟩ := ok v (by simp)
    by_cases hv' : 3 ≤ deg G v.val
    · exact ⟨0,.stop hv hv'⟩
    obtain ⟨ht,hn⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    obtain ⟨n,hr⟩ := ih ht hl (fun i hi => ok _ (by simp [hi])) v.val
      (fun i hi he => hn ((Subtype.ext he : i = v) ▸ hi))
    exact ⟨n+1,.step hv (by omega) h (hj w (by simp)) hr⟩

private lemma Arm.line (t : Arm G u x a b z) : ∃ n, Line G x a z n := by
  obtain ⟨i,oi,di⟩ := t.toTri.branch
  obtain ⟨p,hp⟩ := (t.route oi).exists_isPath
  have dz := t.toBase.minD (t.toTri.out.mp t.oz).1
  by_cases high : 3 ≤ deg G z
  · exact ⟨0,.inl ⟨rfl,high⟩⟩
  have make {v l : {j | Out G x j}} (p : (G.induce {j | Out G x j}).Walk v l)
      (hp : p.IsPath) (hv : v.val = z) (hl : 3 ≤ deg G l.val) :
      ∃ n, Line G x a z n := by
    cases p with
    | nil => rw [hv] at hl; contradiction
    | @cons v w l h p =>
      obtain ⟨ht,hn⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
      have away (j) (hj : j ∈ p.support) : j.val ≠ z := by
        intro he
        exact hn ((Subtype.ext (he.trans hv.symm) : j = v) ▸ hj)
      obtain ⟨n,hr⟩ := walk_run p ht hl (fun j => Out G x j ∧ j ≠ z)
        (fun j hj => ⟨⟨j.property,away j hj⟩,t.toBase.minD (t.toTri.out.mp j.property).1⟩)
        z away
      exact ⟨n+1,.inr ⟨w.val,n,rfl,by omega,hv ▸ (show G.Adj v.val w.val from h),
        (t.toTri.out.mp w.property).2.2.1,hr⟩⟩
  exact make p hp rfl di

private abbrev Track (G : SimpleGraph V) (a : V) :=
  Run G (fun i => i ≠ a) (num G a)

private def Mark (G : SimpleGraph V) (a i : V) (n : ℕ) :=
  i ≠ a ∧ num G a i = 1 ∧ ∃ j m, n = m+1 ∧ G.Adj i j ∧ Track G a i j m

variable {m n : ℕ} {P : V → Prop} {D : V → ℕ}

omit [Fintype V] in
private lemma Run.first (h : Run G P D i j n) : P j := by cases h <;> assumption

private lemma Run.convert (h : Run G P D i j n)
    (ok : ∀ l, P l → l ≠ a ∧ num G a l = D l) : Track G a i j n := by
  induction h with
  | stop h d => exact .stop (ok _ h).1 (by rw [(ok _ h).2]; exact d)
  | step h d e ne _ ih => exact .step (ok _ h).1 ((ok _ h).2.trans d) e ne ih

private lemma CardMap.track (h : CardMap G K a b f) (r : Track G a i j n) :
    Track K b (f i) (f j) n := by
  induction r with
  | stop hq hd => exact .stop (h.away hq) (by rw [← h.num_eq hq]; exact hd)
  | step hq hd he hn r ih =>
    exact .step (h.away hq) ((h.num_eq hq).symm.trans hd)
      ((h.adj _ hq _ r.first).mp he) (f.injective.ne hn) ih

private lemma CardMap.mark (h : CardMap G K a b f) (r : Mark G a i n) :
    Mark K b (f i) n := by
  obtain ⟨hi,hd,j,m,rfl,e,q⟩ := r
  exact ⟨h.away hi,(h.num_eq hi).symm.trans hd,f j,m,rfl,
    (h.adj _ hi _ q.first).mp e,h.track q⟩

private lemma unique_next (hi : i ≠ a) (e : G.Adj j i) (d : num G a j = 2)
    (hz : z ≠ a) (hw : w ≠ a) (ez : G.Adj j z) (ew : G.Adj j w)
    (nz : z ≠ i) (nw : w ≠ i) : z = w := by
  obtain ⟨p,q,_,_,_,_,_,h⟩ := pair_of_two d
  have := h i hi e
  have := h z hz ez
  have := h w hw ew
  grind

private lemma track_unique (hi : i ≠ a) (e : G.Adj i j) (r : Track G a i j n)
    (s : Track G a i j m) : n = m := by
  induction r generalizing m with
  | stop _ hd =>
    cases s with
    | stop => rfl
    | step _ d => omega
  | step hq hd he hn r ih =>
    cases s with
    | stop _ d => omega
    | step _ _ he' hn' r' =>
      have eq := unique_next hi e.symm hd r.first r'.first he he' hn hn'
      cases eq
      exact congrArg Nat.succ (ih hq he r')

private lemma one_unique (d : num G a i = 1) (hj : j ≠ a) (hz : z ≠ a)
    (e : G.Adj i j) (e' : G.Adj i z) : j = z := by
  obtain ⟨v,hv⟩ := card_eq_one.mp d
  have h (l) (hl : l ≠ a) (he : G.Adj i l) : l = v := by
    have hm : l ∈ (univ.erase a).filter (G.Adj i) := by simp [hl,he]
    simpa only [hv,mem_singleton] using hm
  exact (h _ hj e).trans (h _ hz e').symm

private lemma Mark.unique (r : Mark G a i n) (s : Mark G a i m) : n = m := by
  obtain ⟨hi,d,j,l,rfl,e,t⟩ := r
  obtain ⟨_,_,k,p,rfl,e',t'⟩ := s
  have eq := one_unique d t.first t'.first e e'
  subst k
  exact congrArg Nat.succ (track_unique hi e t t')


private lemma Arm.dx' (t : Arm G u x a b z) : num G a x = 2 := by
  have := hit t.xa
  have := t.dx
  omega

private lemma Arm.db' (t : Arm G u x a b z) : num G a b = 2 := by
  have := hit t.ab.symm
  have := t.db
  omega

private lemma Arm.du' (t : Arm G u x a b z) : num G a u = 1 := by
  exact (miss (show ¬ G.Adj u a from fun e => t.xa.ne' ((t.leaf a).mp e))).trans t.du

private lemma Arm.leaves (t : Arm G u x a b z) (hi : i ≠ u) (hd : num G a i = 1) :
    i = z ∧ deg G z = 2 := by
  have e : G.Adj a i := by
    by_contra h
    rw [miss (show ¬ G.Adj i a from fun e => h e.symm)] at hd
    have := t.toBase.minD hi
    omega
  have h := hit e.symm
  rcases t.side i e with rfl | rfl | rfl
  · have := t.dx
    omega
  · have := t.db
    omega
  · exact ⟨rfl,by omega⟩

omit [Fintype V] in
private lemma Line.positive (h : Line G x a z n) (hn : 1 ≤ n) : deg G z = 2 := by
  rcases h with ⟨rfl,_⟩ | ⟨_,_,_,hd,_⟩
  · omega
  · exact hd

private lemma Arm.fresh (t : Arm G u x a b z) (h : Line G x a z n)
    (hz : deg G z = 2) : Mark G a z n := by
  rcases h with ⟨_,high⟩ | ⟨r,m,rfl,_,e,_,run⟩
  · omega
  have hd := hit t.az.symm
  refine ⟨t.az.ne',by omega,r,m,rfl,e,run.convert ?_⟩
  intro i hi
  exact ⟨(t.toTri.out.mp hi.1).2.2.1,miss fun he => hi.2 (t.unique hi.1 he.symm)⟩

private lemma Arm.old (t : Arm G u x a b z) (r : Arm G u x b a w)
    (hz : deg G z = 2) (h : Line G x b w m) : Mark G a u (m + 3) := by
  have clean (i) (hi : Out G x i) (hd : deg G i ≠ 2) : num G a i = deg G i :=
    miss fun e => hd ((congrArg (deg G) (t.unique hi e.symm)).trans hz)
  have ow := t.toTri.out.mp r.oz
  have run : Track G a b w m := by
    rcases h with ⟨rfl,hw⟩ | ⟨j,l,rfl,dw,ej,nj,q⟩
    · exact .stop ow.2.2.1 (by rw [clean _ r.oz (by omega)]; exact hw)
    have nw : ¬ G.Adj w a := by
      intro e
      have d : num G b w = 1 := by have := hit r.az.symm; omega
      exact (t.toTri.out.mp q.first.1).2.2.1 (one_unique d nj t.ab.ne ej e)
    refine .step ow.2.2.1 ((miss nw).trans dw) ej nj ?_
    -- A degree-two vertex traversed in the interior already has both
    -- neighbours on the run. Its degree is unchanged by the deletion.
    have aux {p i n} (v : Run G (fun i => Out G x i ∧ i ≠ w) (deg G) p i n)
        (op : Out G x p) (ep : G.Adj p i) : Track G a p i n := by
      induction v with
      | stop hi hd =>
        exact .stop (t.toTri.out.mp hi.1).2.2.1
          (by rw [clean _ hi.1 (by omega)]; exact hd)
      | @step p i j n hi hd e ne v ih =>
        have hn : ¬ G.Adj i a := by
          intro ha
          have d : num G p i = 1 := by have := hit ep.symm; omega
          exact (t.toTri.out.mp v.first.1).2.2.1
            (one_unique d ne (t.toTri.out.mp op).2.2.1.symm e ha)
        exact .step (t.toTri.out.mp hi.1).2.2.1 ((miss hn).trans hd) e ne (ih hi.1 e)
    exact aux q r.oz ej
  exact ⟨t.au.symm,t.du',x,m+2,rfl,t.ux,
    .step t.xa.ne t.dx' t.xb t.bu (.step t.ab.ne' t.db' r.az r.oz.1 run)⟩

private lemma Arm.support (t : Arm G u x a b z) (h : Line G x a z n)
    (hn : 2 ≤ n) (hi : i ≠ a) (hd : num G a i = 1)
    (hj : j ≠ a) (e : G.Adj i j) : num G a j = 2 := by
  by_cases hu : i = u
  · subst i
    rw [(t.leaf j).mp e,t.dx']
  obtain ⟨rfl,hz⟩ := t.leaves hu hd
  obtain ⟨_,_,l,m,rfl,el,q⟩ := t.fresh h hz
  have he := one_unique hd hj q.first e el
  subst j
  cases q with
  | stop => omega
  | step _ d => exact d

variable {c d v l : V}

private lemma Arm.force (t : Arm G u x a b z) (h : Line G x a z n)
    (hn : 2 ≤ n) (k : Base K u y) (g : CardMap G K a c f) :
    c ≠ u ∧ K.Adj y c := by
  have cu : c ≠ u := by
    intro he
    subst c
    have := k.low _ (g.away t.au.symm)
    rw [← g.num_eq t.au.symm,t.du'] at this
    omega
  have cy : c ≠ y := by
    intro he
    subst c
    have zero : num K y u = 0 := by have := hit k.ux; have := k.du; omega
    have hi := g.rev.away k.ux.ne
    have he := g.rev.num_eq k.ux.ne
    by_cases hu : f.symm u = u
    · rw [hu,t.du'] at he
      omega
    have := t.toBase.minD hu
    have := drop_eq G a (f.symm u)
    have hle : (if G.Adj (f.symm u) a then 1 else 0) ≤ 1 := by split <;> omega
    omega
  have du : num K c u = 1 := by
    exact (miss (show ¬ K.Adj u c from fun e => cy ((k.leaf c).mp e))).trans k.du
  have hx := t.support h hn (g.rev.away cu.symm)
    ((g.rev.num_eq cu.symm).symm.trans du) (g.rev.away cy.symm)
    ((g.rev.adj _ cu.symm _ cy.symm).mp k.ux)
  rw [← g.rev.num_eq cy.symm] at hx
  refine ⟨cu,?_⟩
  by_contra bad
  rw [miss bad,k.dx] at hx
  omega

private lemma Arm.fill (t : Arm G u x a b z) (r : Arm K u y c d v)
    (hz : deg G z = 2) (g : CardMap G K a c f) (fu : f u = u) :
    Nonempty (G ≃g K) := by
  have fx : f x = y := by
    have e := (g.adj _ t.au.symm _ t.xa.ne).mp t.ux
    rw [fu] at e
    exact (r.leaf _).mp e
  have fb : f b = d := by
    have h := (g.adj _ t.xa.ne _ t.ab.ne').mp t.xb
    rw [fx] at h
    have ne : f b ≠ u := fun e => t.bu (f.injective (e.trans fu.symm))
    exact (r.coverNbr _ ne h).resolve_left (g.away t.ab.ne')
  have fz : f z = v := by
    have ne : f z ≠ u := fun e => (t.toTri.out.mp t.oz).1 (f.injective (e.trans fu.symm))
    have h := hit t.az.symm
    exact (r.leaves ne ((g.num_eq t.az.ne').symm.trans (by omega))).1
  have edge (i) : G.Adj a i ↔ K.Adj (f a) (f i) := by
    rw [g.atHole]
    constructor
    · intro e
      rcases t.side _ e with rfl | rfl | rfl
      · rw [fx]; exact r.xa.symm
      · rw [fb]; exact r.ab
      · rw [fz]; exact r.az
    · intro e
      rcases r.side _ e with he | he | he
      · rw [f.injective (he.trans fx.symm)]; exact t.xa.symm
      · rw [f.injective (he.trans fb.symm)]; exact t.ab
      · rw [f.injective (he.trans fz.symm)]; exact t.az
  refine ⟨⟨f,?_⟩⟩
  intro i j
  by_cases hi : i = a
  · subst i
    exact (edge _).symm
  by_cases hj : j = a
  · subst j
    rw [K.adj_comm,G.adj_comm]
    exact (edge _).symm
  exact (g.adj i hi j hj).symm

private lemma exchange (t : Arm G u x a b z) (s : Arm G u x b a w)
    (r : Arm K u y c d v) (q : Arm K u y d c l)
    (h : Line G x a z n) (h' : Line G x b w m)
    {p k : ℕ} (j : Line K y c v p) (j' : Line K y d l k)
    (hn : 2 ≤ n) (g : CardMap G K a c f) (no : ¬ Nonempty (G ≃g K)) :
    n = k + 3 ∧ m + 3 = p := by
  have hz := h.positive (by omega)
  have fu : f u ≠ u := fun he => no (t.fill r hz g he)
  have old := g.mark (t.old s hz h')
  obtain ⟨hv,dv⟩ := r.leaves fu old.2.1
  rw [hv] at old
  have newLeaf := g.mark (t.fresh h hz)
  have fz : f z = u := by
    by_contra he
    have e := (r.leaves he newLeaf.2.1).1
    exact (t.toTri.out.mp t.oz).1 (f.injective (e.trans hv.symm))
  rw [fz] at newLeaf
  exact ⟨newLeaf.unique (r.old q dv j'),old.unique (r.fresh j dv)⟩


private lemma Arm.short (_t : Arm G u x a b z) (h : Line G x a z n) (hn : n < 2) :
    3 ≤ deg G z ∨ ∃ i, Out G x i ∧ G.Adj z i ∧ 3 ≤ deg G i := by
  rcases h with ⟨_,d⟩ | ⟨i,m,rfl,_,e,_,q⟩
  · exact .inl d
  cases q with
  | stop hi hd => exact .inr ⟨i,hi.1,e,hd⟩
  | step => omega

private lemma Arm.two_steps (t : Arm G u x a b z) (h : Line G x a z n)
    (hz : deg G z = 2) (e : G.Adj z i) (oi : Out G x i) (di : deg G i = 2)
    (ej : G.Adj i j) (nj : j ≠ z) (dj : 3 ≤ deg G j) : n = 2 := by
  rcases h with ⟨_,d⟩ | ⟨p,m,rfl,_,ep,np,q⟩
  · omega
  have d : num G a z = 1 := by have := hit t.az.symm; omega
  have eq := one_unique d np (t.toTri.out.mp oi).2.2.1 ep e
  subst p
  cases q with
  | stop _ hd => omega
  | step _ _ er nr q =>
    have d' : num G z i = 1 := by have := hit e.symm; omega
    have eq' := one_unique d' nr nj er ej
    cases eq'
    cases q with
    | stop => rfl
    | step _ hd => omega

private lemma Arm.compare (t : Arm G u x a b z) (s : Arm G u x b a w)
    (r : Arm K u y c d v) (q : Arm K u y d c l)
    (h : Line G x a z n) (h' : Line G x b w m)
    {p k : ℕ} (j : Line K y c v p) (j' : Line K y d l k)
    (hn : 2 ≤ n) (g : CardMap G K a c f)
    {σ : V ≃ V} (sc : σ a = c) (maps : ∀ i, ∃ g, CardMap G K i (σ i) g)
    (no : ¬ Nonempty (G ≃g K)) : n ≠ 2 ∧ m < 2 := by
  obtain ⟨h₁,h₂⟩ := exchange t s r q h h' j j' hn g no
  refine ⟨by omega,?_⟩
  by_contra! hm
  obtain ⟨g',hg⟩ := maps b
  obtain ⟨hu,he⟩ := s.force h' hm r.toBase hg
  have sd := (r.coverNbr _ hu he).resolve_left
    (fun e => t.ab.ne' (σ.injective (e.trans sc.symm)))
  rw [sd] at hg
  obtain ⟨h₃,h₄⟩ := exchange s t q r h' h j' j hm hg no
  omega

private lemma Arm.bound (t : Arm G u x a b z) (s : Arm G u x b a w)
    (r : Arm K u y c d v) (q : Arm K u y d c l)
    (h : Line G x a z n) (h' : Line G x b w m)
    {p k : ℕ} (j : Line K y c v p) (j' : Line K y d l k)
    {σ : V ≃ V} (maps : ∀ i, ∃ g, CardMap G K i (σ i) g)
    (no : ¬ Nonempty (G ≃g K)) : n ≠ 2 ∧ (2 ≤ n → m < 2) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨g,hg⟩ := maps a
    obtain ⟨hu,he⟩ := t.force h hn r.toBase hg
    rcases r.coverNbr _ hu he with e | e
    · rw [e] at hg
      have h0 := t.compare s r q h h' j j' hn hg e maps no
      exact ⟨h0.1,fun _ => h0.2⟩
    · rw [e] at hg
      have h0 := t.compare s q r h h' j' j hn hg e maps no
      exact ⟨h0.1,fun _ => h0.2⟩
  exact ⟨by omega,by omega⟩

private lemma residual (t : Tri G u x a b) (r : Tri K u y c d)
    {σ : V ≃ V} (maps : ∀ i, ∃ g, CardMap G K i (σ i) g)
    (no : ¬ Nonempty (G ≃g K)) :
    (∃ i z, (i ≠ u ∧ G.Adj x i ∧ Out G x z ∧ G.Adj i z) ∧
      (3 ≤ deg G z ∨ ∃ j, Out G x j ∧ G.Adj z j ∧ 3 ≤ deg G j)) ∧
    ¬ ∃ i z j l, (i ≠ u ∧ G.Adj x i ∧ Out G x z ∧ G.Adj i z) ∧
      deg G z = 2 ∧ Out G x j ∧ G.Adj z j ∧ deg G j = 2 ∧
      Out G x l ∧ G.Adj j l ∧ l ≠ z ∧ 3 ≤ deg G l := by
  obtain ⟨z,A⟩ := t.exit
  obtain ⟨w,B⟩ := t.flip.exit
  obtain ⟨v,C⟩ := r.exit
  obtain ⟨l,D⟩ := r.flip.exit
  obtain ⟨n,h⟩ := A.line
  obtain ⟨m,h'⟩ := B.line
  obtain ⟨p,j⟩ := C.line
  obtain ⟨k,j'⟩ := D.line
  have ha := A.bound B C D h h' j j' maps no
  have hb := B.bound A C D h' h j j' maps no
  constructor
  · by_cases hn : n < 2
    · exact ⟨a,z,⟨t.au,t.xa,A.oz,A.az⟩,A.short h hn⟩
    exact ⟨b,w,⟨t.bu,t.xb,B.oz,B.az⟩,B.short h' (ha.2 (by omega))⟩
  rintro ⟨i,z',j',l',⟨hu,hx,oz,ez⟩,dz,oj,ej,dj,_,el,ne,dl⟩
  rcases t.coverNbr i hu hx with rfl | rfl
  · have he := A.unique oz ez
    subst z'
    exact ha.1 (A.two_steps h dz ej oj dj el ne dl)
  · have he := B.unique oz ez
    subst z'
    exact hb.1 (B.two_steps h' dz ej oj dj el ne dl)

private lemma support_map (t : Base G u x) (k : Base K u y)
    (core : ∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ K.Adj i j)
    (fu : f u = u) (fx : f x = y)
    (rest : ∀ i ≠ u, i ≠ x → ∀ j ≠ u, j ≠ x → (G.Adj i j ↔ G.Adj (f i) (f j))) :
    CardMap G K x y f := by
  have leaf (i) (hi : i ≠ x) : G.Adj u i ↔ K.Adj (f u) (f i) := by
    rw [fu,t.leaf,k.leaf,← fx,f.injective.eq_iff]
  refine ⟨fx,?_⟩
  intro i hi j hj
  by_cases hu : i = u
  · subst i
    exact leaf j hj
  by_cases hv : j = u
  · subst j
    rw [G.adj_comm,K.adj_comm]
    exact leaf i hi
  exact (rest i hu hi j hv hj).trans (core _
    (fun e => hu (f.injective (e.trans fu.symm))) _
    (fun e => hv (f.injective (e.trans fu.symm))))

/- The common leaf card is rooted only up to its automorphism group. -/
private lemma orbit_iff (t : Base G u x) (k : Base K u y)
    (core : ∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ K.Adj i j) :
    Nonempty (G ≃g K) ↔ ∃ g : V ≃ V, g u = u ∧ g x = y ∧
      ∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ G.Adj (g i) (g j) := by
  constructor
  · rintro ⟨g⟩
    have gu : g u = u := by
      by_contra e
      have he : deg G u = deg K (g u) := by
        rw [← total,← total]
        apply Finset.card_equiv g.toEquiv
        intro i
        simp only [mem_filter,mem_univ,true_and]
        exact g.map_rel_iff.symm
      have := k.minD e
      rw [t.du] at he
      omega
    have gy := g.map_rel_iff.mpr t.ux
    rw [gu] at gy
    refine ⟨g.toEquiv,gu,(k.leaf _).mp gy,?_⟩
    intro i hi j hj
    exact g.map_rel_iff.symm.trans (core _
      (fun e => hi (g.injective (e.trans gu.symm))) _
      (fun e => hj (g.injective (e.trans gu.symm)))).symm
  rintro ⟨g,gu,gx,hg⟩
  have leaf (i) : G.Adj u i ↔ K.Adj (g u) (g i) := by
    rw [gu,t.leaf,k.leaf,← gx,g.injective.eq_iff]
  refine ⟨⟨g,?_⟩⟩
  intro i j
  by_cases hi : i = u
  · subst i
    exact (leaf _).symm
  by_cases hj : j = u
  · subst j
    rw [K.adj_comm,G.adj_comm]
    exact (leaf _).symm
  exact ((hg i hi j hj).trans (core _
    (fun e => hi (g.injective (e.trans gu.symm))) _
    (fun e => hj (g.injective (e.trans gu.symm))))).symm

end

theorem main : H1 → H2 → H3 → OMA.R_mse_23945_c2_R1_H1_R1.H1 := by
  intro large cut short V _ hn G H ng nh hd cg ch E d gap u x y leaf xy yu
    near low S conn balanced components triangle surplus _ _ twins dy size overlap move witness
  have ux : G.Adj u x := (leaf x).mpr rfl
  by_cases dx : deg G x ≠ 3
  · have hx : 2 ≤ num G u x := low x ux.ne'
    have := hit ux.symm
    have h4 : 4 ≤ deg G x := by omega
    exact large V hn G H ng nh hd cg ch u x y leaf xy yu low conn surplus dy move
      witness gap near balanced twins overlap size h4
  have dx : deg G x = 3 := not_not.mp dx
  by_cases two : ∀ v ≠ u, (G.induce {i | i ≠ u ∧ i ≠ v}).Connected
  · obtain ⟨outside,localTri⟩ := triangle dx two
    have wide : 2 * Fintype.card V + 3 < ∑ i, deg G i := by
      change Fintype.card V + deg G x < G.edgeSet.ncard + 2 at surplus
      unfold deg
      rw [sum_deg]
      omega
    have t : Base G u x := ⟨leaf,low,dx,two,wide⟩
    obtain ⟨a,b,ab,au,bu,xa,xb,coverNbr⟩ := t.nbr
    obtain ⟨da,eab⟩ := localTri a au b bu ab xa xb
    have db := (localTri b bu a au ab.symm xb xa).1
    have tri : Tri G u x a b := ⟨t,au,bu,xa,xb,eab,da,db,coverNbr⟩
    obtain ⟨e,he,hy⟩ := move
    let K := H.comap e
    have k : Base K u y := t.pull hn hd e he hy yu xy dy
    have core : ∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ K.Adj i j := he
    obtain ⟨f,fu,fx,hf⟩ := witness.1
    have card := support_map t k core fu fx hf
    obtain ⟨c,d',r⟩ := tri.transfer k core card fu
    obtain ⟨σ,maps⟩ := deck_maps hd e
    by_cases orbit : ∃ g : V ≃ V, g u = u ∧ g x = y ∧
        ∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ G.Adj (g i) (g j)
    · obtain ⟨g⟩ := (orbit_iff t k core).mpr orbit
      exact ⟨g.trans (SimpleGraph.Iso.comap e H)⟩
    have no := mt (orbit_iff t k core).mp orbit
    exact short V hn G H ng nh hd cg ch u x y leaf xy yu low conn surplus dy
      ⟨e,he,hy⟩ witness gap near dx two outside localTri (residual tri r maps no)
  · have sep : ∃ v ≠ u, ¬ (G.induce {i | i ≠ u ∧ i ≠ v}).Connected := by
      by_contra! h
      exact two h
    exact cut V hn G H ng nh hd cg ch u x y leaf xy yu low conn surplus dy move
      witness gap near balanced twins overlap dx (components dx) sep

end OMA.R_mse_23945_c2_R1_H1_R1_H1_R1

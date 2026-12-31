import OMAReductions.R_mse_23945_c2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Moving a single leaf on a fixed core

Normalize at a specified simple attachment. In this labelling both graphs
agree away from one vertex. Counting embeddings with a complete copy of
the core locates the new end of the edge in the original orbit. A second
probe rules out adding it at an already occupied site.

In the other direction, even when only part of the core is retained,
one may require that the entire exterior be visible. The probes below
keep the full adjacency relation. In particular they allow connected
degree sequence tests with both leaves retained, at arbitrary orders.

The permutation counting and card transport arguments are adapted from
LeafRec in the parent. Here recognition uses just the maximal minimum
degree two set, without a choice of rooted tree codes.
-/

namespace OMA.R_mse_23945_c2_R1_H1_R1_H2_R1

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
open Finset
open scoped Classical

noncomputable section

variable {V : Type} {G H K : SimpleGraph V} {S U A C D : Finset V}
  {u v x y z i j : V} {σ f g : V ≃ V}

private def nbr (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

private def Agree (G H : SimpleGraph V) (S : Finset V) (x : V) :=
  ∀ i ∈ S, i ≠ x → ∀ j ∈ S, j ≠ x → (G.Adj i j ↔ H.Adj i j)

private def Thick (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ x ∈ C, 2 ≤ (nbr G C x).card

private structure Moves (G : SimpleGraph V) (S : Finset V) (H : SimpleGraph V) (U : Finset V)
    (f : V ≃ V) : Prop where
  mem : ∀ i, i ∈ S ↔ f i ∈ U
  adj : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j ↔ H.Adj (f i) (f j)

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

private def LeafAt (G : SimpleGraph V) (u x : V) := ∀ j, G.Adj u j ↔ j = x

private lemma LeafAt.edge (h : LeafAt G u x) : G.Adj u x := (h _).mpr rfl
private lemma LeafAt.ne (h : LeafAt G u x) : u ≠ x := h.edge.ne

private lemma LeafAt.deg (h : LeafAt G u x) : (G.neighborSet u).ncard = 1 :=
  Set.ncard_eq_one.mpr ⟨x,by ext j; exact h j⟩

private lemma exists_parent (h : (G.neighborSet u).ncard = 1) : ∃ x, LeafAt G u x := by
  obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp h
  exact ⟨x,fun j => Set.ext_iff.mp hx j⟩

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


private structure Core (G : SimpleGraph V) (C : Finset V) : Prop where
  thick : Thick G C
  maximal : ∀ B, Thick G B → B ⊆ C

private lemma Core.avoid (h : Thick G C) (hu : LeafAt G u x) : u ∉ C := by
  intro hc
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (h u hc)
  exact hab (((hu a).mp (mem_filter.mp ha).2).trans ((hu b).mp (mem_filter.mp hb).2).symm)

private lemma Core.follows [Fintype V] (hc : Core G C) (ha : Agree G H univ u)
    (hx : LeafAt G u x) (hy : LeafAt H u y) : Core H C := by
  have shift (B : Finset V) (hu : u ∉ B) (a : V) (ha' : a ∈ B) :
      nbr G B a = nbr H B a := by
    ext b
    simp only [nbr,mem_filter]
    exact and_congr_right fun hb => ha _ (mem_univ _) (fun e => hu (e ▸ ha'))
      _ (mem_univ _) (fun e => hu (e ▸ hb))
  constructor
  · intro a h
    rw [← shift C (Core.avoid hc.thick hx) a h]
    exact hc.thick _ h
  intro B hb
  apply hc.maximal
  intro a h
  rw [shift B (Core.avoid hb hy) a h]
  exact hb _ h

variable [Fintype V]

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

omit [Fintype V] in
private lemma Concord.recognize (h : Concord G H A f g)
    (hx : Core G C) (hy : Core H D) (he : C.card = D.card)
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
  have hs := hy.maximal _ (hm.thick (Finset.Subset.refl _) hx.thick)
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
    (hx : Core G C) (hy : Core H D) (he : C.card = D.card)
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

/-! ## Counting with a complete core -/

omit [Fintype V] in
private lemma Moves.pull_self (h : Moves G C G C f) : pull f C = C := by
  ext i
  rw [mem_pull,← h.mem]

private lemma Concord.carries (h : Concord G H C f g)
    (hc : Core G C) (hk : Core H C) (ha : Agree G H univ u) (hu : u ∉ C)
    (hf : Moves G C G C f) : Moves G C G C g := by
  have hg := h.recognize hc hk rfl hf.pull_self
  have hm (i : V) : i ∈ C ↔ g i ∈ C := by rw [← mem_pull (f := g),hg]
  refine ⟨hm,?_⟩
  intro i hi j hj
  exact ((hf.adj _ hi _ hj).trans (h _ hi _ hj)).trans
    (ha _ (mem_univ _) (fun e => hu (e ▸ (hm _).mp hi))
      _ (mem_univ _) (fun e => hu (e ▸ (hm _).mp hj))).symm

private lemma Agree.reverse (h : Agree G H univ u) : Agree H G univ u :=
  fun _ hi hi' _ hj hj' => (h _ hi hi' _ hj hj').symm

omit [Fintype V] in
private lemma moves_id (G : SimpleGraph V) (C : Finset V) :
    Moves G C G C (Equiv.refl V) :=
  ⟨fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

private lemma core_same (ha : Agree G H univ u) (hu : u ∉ C) :
    Moves G C G C f → Moves H C H C f := by
  intro h
  have e (i) (hi : i ∈ C) (j) (hj : j ∈ C) : G.Adj i j ↔ H.Adj i j :=
    ha _ (mem_univ _) (fun he => hu (he ▸ hi)) _ (mem_univ _) (fun he => hu (he ▸ hj))
  exact ⟨h.mem,fun i hi j hj => ((e i hi j hj).symm.trans (h.adj _ hi _ hj)).trans
    (e _ ((h.mem _).mp hi) _ ((h.mem _).mp hj))⟩

private lemma tally_exchange {P Q : (V ≃ V) → Prop}
    (h : tally P = tally Q) (hp : P (Equiv.refl V)) (hq : ¬ Q (Equiv.refl V)) :
    ∃ f, Q f ∧ ¬ P f := by
  by_contra! he
  unfold tally at h
  apply h.symm.not_lt
  apply Finset.sum_lt_sum
  · intro f _
    by_cases hf : Q f
    · simp [hf,he f hf]
    simp [hf]
  exact ⟨Equiv.refl V,mem_univ _,by simp [hp,hq]⟩

/-- With the core labelled, every lost occurrence of an exterior
incidence pattern forces a new occurrence in another labelling. -/
private lemma MatchDeck.exchange (hd : MatchDeck G H σ)
    (hc : Core G C) (hk : Core H C) (ha : Agree G H univ u) (hu : u ∉ C)
    (hs : S ≠ univ) (hcs : C ⊆ S) {P Q : (V ≃ V) → Prop}
    (ht : ∀ f g, Concord G H S f g → (P f ↔ Q g))
    (hp : P (Equiv.refl V)) (hq : ¬ Q (Equiv.refl V)) :
    ∃ f, Moves G C G C f ∧ Q f ∧ ¬ P f := by
  have e : tally (fun f => Moves G C G C f ∧ P f) =
      tally (fun f => Moves G C G C f ∧ Q f) := by
    apply hd.raw hs
    intro f g h
    refine and_congr ⟨(h.sub hcs).carries hc hk ha hu,?_⟩ (ht _ _ h)
    intro hg
    exact core_same ha.reverse hu
      ((h.sub hcs).symm.carries hk hc ha.reverse hu (core_same ha hu hg))
  obtain ⟨f,⟨hf,hq'⟩,hn⟩ := tally_exchange e ⟨moves_id _ _,hp⟩ (fun h => hq h.2)
  exact ⟨f,hf,hq',fun h => hn ⟨hf,h⟩⟩

private lemma proper_of_size (hs : S.card < Fintype.card V) : S ≠ univ := by
  intro e
  rw [e,card_univ] at hs
  exact lt_irrefl _ hs

private lemma MatchDeck.site (hd : MatchDeck G H σ)
    (hc : Core G C) (hk : Core H C) (ha : Agree G H univ u)
    (hx : LeafAt G u x) (hy : LeafAt H u y) (hxc : x ∈ C) (hne : x ≠ y)
    (hn : C.card + 2 ≤ Fintype.card V) :
    ∃ f : V ≃ V, Moves G C G C f ∧ f x = y := by
  have hu := Core.avoid hc.thick hx
  have hs : insert u C ≠ univ := proper_of_size (by rw [card_insert_of_notMem hu]; omega)
  obtain ⟨f,hf,he,hn'⟩ := hd.exchange hc hk ha hu hs (subset_insert _ _)
    (P := fun f => G.Adj (f u) (f x)) (Q := fun f => H.Adj (f u) (f x))
    (fun _ _ h => h _ (mem_insert_self _ _) _ (mem_insert_of_mem hxc))
    hx.edge (fun h => hne ((hy x).mp h))
  have hfu : f u = u := by
    by_contra h
    exact hn' ((ha _ (mem_univ _) h _ (mem_univ _)
      (fun e => hu (e ▸ (hf.mem _).mp hxc))).mpr he)
  rw [hfu] at he
  exact ⟨f,hf,(hy _).mp he⟩

/-- When two exterior vertices still give a proper probe, a new pair
of edges at the receiving site would cost a pair at the donating site. -/
private lemma MatchDeck.bare (hd : MatchDeck G H σ)
    (hc : Core G C) (hk : Core H C) (ha : Agree G H univ u)
    (hx : LeafAt G u x) (hy : LeafAt H u y) (hyc : y ∈ C) (hne : x ≠ y)
    (hsingle : ∀ w ∉ C, G.Adj x w → w = u)
    (hn : C.card + 3 ≤ Fintype.card V) :
    ∀ v ∉ C, ¬ G.Adj y v := by
  intro v hv hev
  have hu := Core.avoid hc.thick hx
  have hvu : v ≠ u := by
    rintro rfl
    exact hne ((hx _).mp hev.symm).symm
  have hs : insert u (insert v C) ≠ univ := proper_of_size (by
    have := card_insert_le u (insert v C)
    rw [card_insert_of_notMem hv] at this
    omega)
  have hsub : C ⊆ insert u (insert v C) := (subset_insert _ _).trans (subset_insert _ _)
  have hyv := (ha _ (mem_univ _) (fun e => hu (e ▸ hyc)) _ (mem_univ _) hvu).mp hev
  obtain ⟨f,hf,⟨h₁,h₂⟩,h₃⟩ := hd.symm.exchange hk hc ha.reverse hu hs hsub
    (P := fun f => H.Adj (f y) (f u) ∧ H.Adj (f y) (f v))
    (Q := fun f => G.Adj (f y) (f u) ∧ G.Adj (f y) (f v))
    (fun _ _ h => and_congr (h _ (hsub hyc) _ (mem_insert_self _ _))
      (h _ (hsub hyc) _ (mem_insert_of_mem (mem_insert_self _ _))))
    ⟨hy.edge.symm,hyv⟩ (fun h => hne ((hx y).mp h.1.symm).symm)
  have hfy : f y ≠ u := fun e => hu (e ▸ (hf.mem _).mp hyc)
  have hne' : f y ≠ x := by
    intro he
    rw [he] at h₁ h₂
    have a := hsingle _ (fun h => hu ((hf.mem _).mpr h)) h₁
    have b := hsingle _ (fun h => hv ((hf.mem _).mpr h)) h₂
    exact hvu (f.injective (b.trans a.symm))
  have step (w : V) (hw : G.Adj (f y) w) : H.Adj (f y) w := by
    by_cases e : w = u
    · subst w
      exact (hne' ((hx _).mp hw.symm)).elim
    exact (ha _ (mem_univ _) hfy _ (mem_univ _) e).mp hw
  exact h₃ ⟨step _ h₁,step _ h₂⟩

/-! ## Unlabelled counts with all exterior vertices present -/

omit [Fintype V] in
private lemma image_test (f : V ≃ V) (A : Finset V) (i : V) : f i ∈ A.image f ↔ i ∈ A := by simp

private lemma factor (C A : Finset V) (P : Finset V → Prop) :
    tally (fun f => P (A.image f) ∧ Retains Aᶜ C f) =
      ((C.powersetCard A.card).filter P).card * tally (fun f => A.image f = A) := by
  let L := (C.powersetCard A.card).filter P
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
  rw [← show L = (C.powersetCard A.card).filter P from rfl,heq]
  unfold tally
  rw [sum_comm (s := L)]
  refine sum_congr rfl fun f _ => ?_
  have hs : A.image f ∈ L ↔ P (A.image f) ∧ Retains Aᶜ C f := by
    have he : Retains Aᶜ C f ↔ A.image f ⊆ C := by
      constructor
      · intro hr j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        have h : i ∈ Aᶜ ∪ pull f C := by rw [show Aᶜ ∪ pull f C = univ from hr]; simp
        exact mem_pull.mp ((mem_union.mp h).resolve_left (fun h' => mem_compl.mp h' hi))
      intro h
      unfold Retains
      apply Finset.eq_univ_of_forall
      intro i
      by_cases hi : i ∈ A
      · exact mem_union.mpr (.inr (mem_pull.mpr (h (mem_image_of_mem _ hi))))
      exact mem_union.mpr (.inl (mem_compl.mpr hi))
    simp [L,he,card_image_of_injective _ f.injective,and_comm]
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

private def Spectrum (G H : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ n, 0 < n → n ≤ C.card → ∀ P Q : Finset V → Prop,
    (∀ A : Finset V, ∀ f : V ≃ V,
      (∀ i ∉ A, ∀ j ∉ A, G.Adj i j ↔ H.Adj (f i) (f j)) → (P A ↔ Q (A.image f))) →
    ((C.powersetCard n).filter P).card = ((C.powersetCard n).filter Q).card

private lemma MatchDeck.spectrum (hd : MatchDeck G H σ) (hc : Core G C) (hk : Core H C) :
    Spectrum G H C := by
  intro n hn hle P Q hp
  obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq hle
  subst n
  have hs : Aᶜ ≠ univ := by
    obtain ⟨a,ha⟩ := card_pos.mp hn
    intro he
    exact mem_compl.mp (show a ∈ Aᶜ by rw [he]; simp) ha
  have h := hd.retain hc hk rfl hs (P := fun f => P (A.image f))
    (Q := fun f => Q (A.image f)) (by
      intro f g h
      have e : (A.image f).image (f.symm.trans g) = A.image g := by
        rw [image_image]
        congr 1
        funext i
        simp
      rw [← e]
      apply hp
      intro i hi j hj
      have h₁ : f.symm i ∈ Aᶜ := mem_compl.mpr fun hi' =>
        hi (mem_image.mpr ⟨_,hi',f.apply_symm_apply _⟩)
      have h₂ : f.symm j ∈ Aᶜ := mem_compl.mpr fun hj' =>
        hj (mem_image.mpr ⟨_,hj',f.apply_symm_apply _⟩)
      simpa using h _ h₁ _ h₂)
  rw [factor C A P,factor C A Q] at h
  have hpos : 0 < tally (fun f => A.image f = A) :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl _,mem_univ _,by simp⟩
  exact Nat.eq_of_mul_eq_mul_right hpos h

/-! ## Deleting outside the core, and deleting a support -/

private lemma MatchDeck.exterior (hd : MatchDeck G H σ)
    (hc : Core G C) (hk : Core H C) (ha : Agree G H univ u) (hu : u ∉ C)
    (hv : v ∉ C) :
    ∃ f : V ≃ V, Moves G C G C f ∧ f v = σ v ∧
      ∀ i ≠ v, ∀ j ≠ v, G.Adj i j ↔ H.Adj (f i) (f j) := by
  obtain ⟨f,hf,he⟩ := hd.2 v
  have e (i) (hi : i ≠ v) (j) (hj : j ≠ v) : G.Adj i j ↔ H.Adj (f i) (f j) :=
    he _ (mem_univ _) hi _ (mem_univ _) hj
  have h : Concord G H C (Equiv.refl V) f :=
    fun _ hi _ hj => e _ (fun h => hv (h ▸ hi)) _ (fun h => hv (h ▸ hj))
  exact ⟨f,h.carries hc hk ha hu (moves_id _ _),hf,e⟩

omit [Fintype V] in
private lemma Core.atMostOne (hc : Core G C) (hv : v ∉ C)
    (hi : i ∈ C) (hj : j ∈ C) (hvi : G.Adj v i) (hvj : G.Adj v j) : i = j := by
  by_contra hn
  have ht : Thick G (insert v C) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw'
    · exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_insert_of_mem hi,hvi⟩,
        j,mem_filter.mpr ⟨mem_insert_of_mem hj,hvj⟩,hn⟩
    exact (hc.thick _ hw').trans (card_le_card (by
      intro a ha
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩))
  exact hv (hc.maximal _ ht (mem_insert_self _ _))

omit [Fintype V] in
private lemma Core.more (hc : Core G C) (hi : i ∈ C) (x : V) :
    ∃ j, j ≠ x ∧ G.Adj i j := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (hc.thick _ hi)
  by_cases he : a = x
  · exact ⟨b,fun h => hab (he.trans h.symm),(mem_filter.mp hb).2⟩
  exact ⟨a,he,(mem_filter.mp ha).2⟩

private lemma isolate
    (hx : LeafAt G u x) (hf : f x = σ x) (he : Agree G (H.comap f) univ x) :
    ∀ j ≠ σ x, ¬ H.Adj (f u) j := by
  intro j hj
  obtain ⟨i,rfl⟩ := f.surjective j
  have hn : i ≠ x := fun h => hj (h ▸ hf)
  exact fun h => hn ((hx _).mp ((he _ (mem_univ _) hx.ne _ (mem_univ _) hn).mpr h))

private lemma MatchDeck.support (hd : MatchDeck G H σ) (hk : Core H C)
    {a : V} (hx : LeafAt G a x) (hy : LeafAt H u y) (hz : LeafAt H v z)
    (hout : ∀ i ∉ C, i = u ∨ i = v) :
    ∃ f : V ≃ V, f x = σ x ∧ ((f a = u ∧ σ x = y) ∨ (f a = v ∧ σ x = z)) ∧
      ∀ i ≠ x, ∀ j ≠ x, G.Adj i j ↔ H.Adj (f i) (f j) := by
  obtain ⟨f,hf,he⟩ := hd.2 x
  have h := isolate hx hf he
  have hn : f a ∉ C := by
    intro hm
    obtain ⟨j,hj,hij⟩ := hk.more hm (σ x)
    exact h j hj hij
  refine ⟨f,hf,?_,fun i hi j hj => he _ (mem_univ _) hi _ (mem_univ _) hj⟩
  rcases hout _ hn with h₁|h₁
  · rw [h₁] at h
    exact .inl ⟨h₁,(show y = σ x by by_contra h'; exact h y h' hy.edge).symm⟩
  rw [h₁] at h
  exact .inr ⟨h₁,(show z = σ x by by_contra h'; exact h z h' hz.edge).symm⟩

/-! ## Extending a move that fixes the rest of the occupied set -/

private lemma Moves.freeze (hf : Moves G C G C f) :
    ∃ e : V ≃ V, (∀ i ∈ C, e i = f i) ∧ ∀ i ∉ C, e i = i := by
  let t := fun i => if i ∈ C then f i else i
  have hi : Function.Injective t := by
    intro i j h
    by_cases a : i ∈ C <;> by_cases b : j ∈ C
    · simp only [t,if_pos a,if_pos b,f.injective.eq_iff] at h
      exact h
    · simp only [t,if_pos a,if_neg b] at h
      exact (b (h ▸ (hf.mem _).mp a)).elim
    · simp only [t,if_neg a,if_pos b] at h
      exact (a (h.symm ▸ (hf.mem _).mp b)).elim
    simpa [t,a,b] using h
  refine ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp hi),?_,?_⟩
  · intro i hi
    change t i = f i
    simp only [t,if_pos hi]
  intro i hi
  change t i = i
  simp only [t,if_neg hi]

private lemma Agree.extend (ha : Agree G H univ u) (hu : u ∉ C) (hxc : x ∈ C)
    (hx : LeafAt G u x) (hy : LeafAt H u y)
    (hs : ∀ v ∉ C, G.Adj x v → v = u)
    (hf : Moves G C G C f) (he : f x = y)
    (hfix : ∀ i ∈ C, (∃ v ∉ C, G.Adj i v) → i ≠ x → f i = i) :
    Nonempty (G ≃g H) := by
  obtain ⟨e,hin,hout⟩ := hf.freeze
  have h₁ (i) (hi : i ∈ C) (j) (hj : j ∉ C) (hn : j ≠ u) (h : G.Adj i j) : e i = i :=
    (hin _ hi).trans (hfix i hi ⟨j,hj,h⟩ (fun a => hn (hs _ hj (a ▸ h))))
  have cross (i) (hi : i ∈ C) (j) (hj : j ∉ C) (hn : j ≠ u) :
      G.Adj i j ↔ G.Adj (e i) (e j) := by
    rw [hout _ hj]
    refine ⟨fun h => by rw [h₁ _ hi _ hj hn h]; exact h,fun h => ?_⟩
    have hmem : e i ∈ C := by rw [hin _ hi]; exact (hf.mem _).mp hi
    have eq : e i = i := e.injective (h₁ _ hmem _ hj hn h)
    rwa [eq] at h
  have leaf (j) : G.Adj u j ↔ H.Adj (e u) (e j) := by
    have eq := (hin _ hxc).trans he
    rw [hout _ hu,hx j,hy (e j),← eq,e.injective.eq_iff]
  refine ⟨⟨e,?_⟩⟩
  intro i j
  by_cases a : i = u
  · subst i
    exact (leaf _).symm
  by_cases b : j = u
  · subst j
    rw [H.adj_comm,G.adj_comm]
    exact (leaf _).symm
  have ne (k : V) (hk : k ≠ u) : e k ≠ u := fun h => hk (e.injective (h.trans (hout _ hu).symm))
  rw [← ha _ (mem_univ _) (ne _ a) _ (mem_univ _) (ne _ b)]
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
  · rw [hin _ hi,hin _ hj]
    exact (hf.adj _ hi _ hj).symm
  · exact (cross _ hi _ hj b).symm
  · exact ⟨fun h => ((cross _ hj _ hi a).mpr h.symm).symm,
      fun h => ((cross _ hj _ hi a).mp h.symm).symm⟩
  rw [hout _ hi,hout _ hj]

omit [Fintype V] in
private lemma leaf_transport (hx : LeafAt G u x) (hy : LeafAt H v y)
    (hu : f u = v) (he : f x = y) (j : V) : G.Adj u j ↔ H.Adj (f u) (f j) := by
  rw [hu,hx j,hy (f j),← he,f.injective.eq_iff]

private lemma glue_pair (ha : Agree G H univ u) (hu : u ∉ C) (hv : v ∉ C)
    (hout : ∀ i ∉ C, i = u ∨ i = v)
    (hx : LeafAt G u x) (hy : LeafAt H u y) (hz : LeafAt G v z) (hz' : LeafAt H v z)
    (hf : ∀ i ∈ C, ∀ j ∈ C, G.Adj i j ↔ G.Adj (f i) (f j))
    (he : (f u = u ∧ f v = v ∧ f x = y ∧ f z = z) ∨
       (f u = v ∧ f v = u ∧ f x = z ∧ f z = y)) : Nonempty (G ≃g H) := by
  have outside (i) (hi : i ∉ C) (j) : G.Adj i j ↔ H.Adj (f i) (f j) := by
    rcases he with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · rcases hout i hi with rfl|rfl
      · exact leaf_transport hx hy a c j
      exact leaf_transport hz hz' b d j
    rcases hout i hi with rfl|rfl
    · exact leaf_transport hx hz' a c j
    exact leaf_transport hz hy b d j
  have ne (i) (hi : i ∈ C) : f i ≠ u := by
    intro e
    rcases he with ⟨a,_⟩|⟨_,b,_⟩
    · exact hu (f.injective (e.trans a.symm) ▸ hi)
    exact hv (f.injective (e.trans b.symm) ▸ hi)
  refine ⟨⟨f,?_⟩⟩
  intro i j
  by_cases hi : i ∈ C
  · by_cases hj : j ∈ C
    · exact ((hf i hi j hj).trans (ha _ (mem_univ _) (ne _ hi) _ (mem_univ _) (ne _ hj))).symm
    rw [H.adj_comm,G.adj_comm]
    exact (outside _ hj _).symm
  exact (outside _ hi _).symm

/-- Two leaves. The two possible matchings of their support cards
remember the isolated vertex and the deleted degree. Determine the
unordered pair under the core action using all proper retained types. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G K : SimpleGraph V), ¬ HasK4Minor G → G.Connected →
  ∀ (C : Finset V) (u v x y z : V), u ≠ v → u ∉ C → v ∉ C →
    (∀ i ∉ C, i = u ∨ i = v) → (∀ i ∈ C, 2 ≤ (C.filter (G.Adj i)).card) →
    x ∈ C → y ∈ C → z ∈ C → x ≠ y → x ≠ z → y ≠ z →
    (∀ i, G.Adj u i ↔ i = x) → (∀ i, K.Adj u i ↔ i = y) →
    (∀ i, G.Adj v i ↔ i = z) → (∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ K.Adj i j) →
    let R := fun f : V ≃ V => (∀ i, i ∈ C ↔ f i ∈ C) ∧
      ∀ i ∈ C, ∀ j ∈ C, G.Adj i j ↔ G.Adj (f i) (f j)
    (∃ f, R f ∧ f x = y) → (∀ f, R f → f x = y → f z ≠ z) →
    (let D := fun a b c d => (G.neighborSet b).ncard = (K.neighborSet d).ncard ∧
       ∃ f : V ≃ V, f a = c ∧ f b = d ∧
       ∀ i ≠ b, ∀ j ≠ b, G.Adj i j ↔ K.Adj (f i) (f j)
     (D u x u y ∧ D v z v z) ∨ (D u x v z ∧ D v z u y)) →
    (∀ n, 0 < n → n ≤ C.card → ∀ P Q : Finset V → Prop,
      (∀ A : Finset V, ∀ f : V ≃ V,
        (∀ i ∉ A, ∀ j ∉ A, G.Adj i j ↔ K.Adj (f i) (f j)) → (P A ↔ Q (A.image f))) →
      ((C.powersetCard n).filter P).card = ((C.powersetCard n).filter Q).card) →
    ∃ f : V ≃ V, (∀ i ∈ C, ∀ j ∈ C, G.Adj i j ↔ G.Adj (f i) (f j)) ∧
      ((f u = u ∧ f v = v ∧ f x = y ∧ f z = z) ∨
       (f u = v ∧ f v = u ∧ f x = z ∧ f z = y))

/-- Larger exterior. The actual displaced leaf travels within its core
orbit, to a bare site. Each exterior deletion is matched by a core
automorphism, and the remaining tests only delete core vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G K : SimpleGraph V), ¬ HasK4Minor G → G.Connected →
  ∀ (C : Finset V) (u x y : V), C.card + 3 ≤ Fintype.card V →
    (∀ i ∈ C, 2 ≤ (C.filter (G.Adj i)).card) →
    (∀ B : Finset V, (∀ i ∈ B, 2 ≤ (B.filter (G.Adj i)).card) → B ⊆ C) →
    u ∉ C → x ∈ C → y ∈ C → x ≠ y →
    (∀ i, G.Adj u i ↔ i = x) → (∀ i, K.Adj u i ↔ i = y) →
    (∀ v ∉ C, G.Adj x v → v = u) → (∀ v ∉ C, ¬ G.Adj y v) →
    (∀ i ≠ u, ∀ j ≠ u, G.Adj i j ↔ K.Adj i j) →
    let M := C.filter fun i => ∃ v ∉ C, G.Adj i v
    let R := fun f : V ≃ V => (∀ i, i ∈ C ↔ f i ∈ C) ∧
      ∀ i ∈ C, ∀ j ∈ C, G.Adj i j ↔ G.Adj (f i) (f j)
    2 ≤ M.card → 2 * Fintype.card V ≤ 2 * C.card + M.card * (M.card + 1) →
    (∃ f, R f ∧ f x = y) →
    (∀ f, R f → f x = y → ∃ i ∈ M, i ≠ x ∧ f i ≠ i) →
    (let Γ := univ.filter R
     let Δ := Γ.filter fun f => ∃ e : G ≃g G, ∀ i ∈ C, e i = f i
     2 ^ M.card * Δ.card ≤ 2 * Γ.card) →
    (∃ i ∈ C, ∃ f g, R f ∧ R g ∧ f i ≠ i ∧ g i ≠ i ∧ f i ≠ g i) →
    (∃ σ : V ≃ V, σ u = u ∧ ∀ w ∉ C, ∃ f, R f ∧ f w = σ w ∧
      ∀ i ≠ w, ∀ j ≠ w, G.Adj i j ↔ K.Adj (f i) (f j)) →
    (∀ n, 0 < n → n ≤ C.card → ∀ P Q : Finset V → Prop,
      (∀ A : Finset V, ∀ f : V ≃ V,
        (∀ i ∉ A, ∀ j ∉ A, G.Adj i j ↔ K.Adj (f i) (f j)) → (P A ↔ Q (A.image f))) →
      ((C.powersetCard n).filter P).card = ((C.powersetCard n).filter Q).card) →
    Nonempty (G ≃g K)

section Helpers

private def SupportCard (G K : SimpleGraph V) (a b c d : V) : Prop :=
  (G.neighborSet b).ncard = (K.neighborSet d).ncard ∧
  ∃ f : V ≃ V, f a = c ∧ f b = d ∧
    ∀ i ≠ b, ∀ j ≠ b, G.Adj i j ↔ K.Adj (f i) (f j)

private lemma MatchDeck.paired (hd : MatchDeck G K σ) (hk : Core K C)
    (hx : LeafAt G u x) (hy : LeafAt K u y) (hz : LeafAt G v z) (hz' : LeafAt K v z)
    (hne : x ≠ z) (hout : ∀ i ∉ C, i = u ∨ i = v) :
    y ≠ z ∧ ((SupportCard G K u x u y ∧ SupportCard G K v z v z) ∨
      (SupportCard G K u x v z ∧ SupportCard G K v z u y)) := by
  obtain ⟨f,hf,ha,he⟩ := hd.support hk hx hy hz' hout
  obtain ⟨g,hg,hb,he'⟩ := hd.support hk hz hy hz' hout
  have ne := σ.injective.ne hne
  have left (i j : V) (a : f u = i) (b : σ x = j) : SupportCard G K u x i j :=
    ⟨by rw [← b]; exact hd.1 x,f,a,hf.trans b,he⟩
  have right (i j : V) (a : g v = i) (b : σ z = j) : SupportCard G K v z i j :=
    ⟨by rw [← b]; exact hd.1 z,g,a,hg.trans b,he'⟩
  rcases ha with ⟨a,b⟩|⟨a,b⟩ <;> rcases hb with ⟨c,d⟩|⟨c,d⟩
  · exact (ne (b.trans d.symm)).elim
  · exact ⟨fun h => ne (b.trans (h.trans d.symm)),.inl ⟨left _ _ a b,right _ _ c d⟩⟩
  · exact ⟨fun h => ne (b.trans (h.symm.trans d.symm)),.inr ⟨left _ _ a b,right _ _ c d⟩⟩
  exact (ne (b.trans d.symm)).elim

private lemma pair_case (ht : H1) (hG : ¬ HasK4Minor G) (hg : G.Connected)
    (hd : MatchDeck G K σ) (hc : Core G C) (hk : Core K C)
    (ha : Agree G K univ u) (hx : LeafAt G u x) (hy : LeafAt K u y)
    (hxc : x ∈ C) (hyc : y ∈ C) (hne : x ≠ y)
    (hz : z ∈ C) (hxz : x ≠ z) (hv : v ∉ C) (hzv : G.Adj z v)
    (huv : u ≠ v) (hn : Fintype.card V = C.card + 2)
    (hf : Moves G C G C f) (he : f x = y)
    (hblock : ∀ g, Moves G C G C g → g x = y →
      ∃ i ∈ C, (∃ w ∉ C, G.Adj i w) ∧ i ≠ x ∧ g i ≠ i) :
    Nonempty (G ≃g K) := by
  have hu := Core.avoid hc.thick hx
  have hout (i) (hi : i ∉ C) : i = u ∨ i = v := by
    have h : ({u,v} : Finset V) = Cᶜ := by
      apply eq_of_subset_of_card_le
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj'
        · exact mem_compl.mpr hu
        rw [mem_singleton.mp hj']
        exact mem_compl.mpr hv
      have hnuv : u ∉ ({v} : Finset V) := by simpa using huv
      rw [card_compl,card_insert_of_notMem hnuv,card_singleton]
      omega
    have h' : i ∈ ({u,v} : Finset V) := by rw [h]; exact mem_compl.mpr hi
    simpa using h'
  have hzG : LeafAt G v z := by
    intro i
    refine ⟨fun hi => ?_,fun h => h.symm ▸ hzv.symm⟩
    by_cases h : i ∈ C
    · exact hc.atMostOne hv h hz hi hzv.symm
    rcases hout _ h with rfl|rfl
    · exact (hv (((hx _).mp hi.symm).symm ▸ hxc)).elim
    exact (hi.ne rfl).elim
  have hzK : LeafAt K v z := by
    intro i
    by_cases h : i = u
    · subst i
      have a : v ≠ y := fun e => hv (e.symm ▸ hyc)
      have b : u ≠ z := fun e => hu (e.symm ▸ hz)
      rw [K.adj_comm,hy v]
      exact iff_of_false a b
    exact (ha _ (mem_univ _) huv.symm _ (mem_univ _) h).symm.trans (hzG i)
  obtain ⟨hyz,hpair⟩ := hd.paired hk hx hy hzG hzK hxz hout
  have moved (g : V ≃ V) (h : Moves G C G C g) (e : g x = y) : g z ≠ z := by
    obtain ⟨i,_,⟨w,hw,hiw⟩,hix,hgi⟩ := hblock g h e
    rcases hout _ hw with rfl|rfl
    · exact (hix ((hx _).mp hiw.symm)).elim
    have hiz : i = z := (hzG _).mp hiw.symm
    exact hiz ▸ hgi
  obtain ⟨g,hg',hmap⟩ := ht V G K hG hg C u v x y z huv hu hv hout hc.thick hxc hyc hz
    hne hxz hyz hx hy hzG (fun _ a _ b => ha _ (mem_univ _) a _ (mem_univ _) b)
    ⟨f,⟨hf.mem,hf.adj⟩,he⟩ (fun g h => moved g ⟨h.1,h.2⟩) hpair (hd.spectrum hc hk)
  exact glue_pair ha hu hv hout hx hy hzG hzK hg' hmap

private lemma two_sites (hc : Core G C) (hx : LeafAt G u x)
    (hm : 2 ≤ (C.filter fun i => ∃ v ∉ C, G.Adj i v).card) :
    C.card + 2 ≤ Fintype.card V ∧
    ∃ z ∈ C, x ≠ z ∧ ∃ v ∉ C, G.Adj z v ∧ u ≠ v := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hm
  obtain ⟨z,hz,hxz⟩ : ∃ z ∈ C.filter (fun i => ∃ v ∉ C, G.Adj i v), x ≠ z := by
    by_cases h : x = a
    · exact ⟨b,hb,fun he => hab (h.symm.trans he)⟩
    exact ⟨a,ha,h⟩
  obtain ⟨hz,v,hv,he⟩ := mem_filter.mp hz
  have huv : u ≠ v := by
    rintro rfl
    exact hxz ((hx _).mp he.symm).symm
  have hn : 1 < (Cᶜ).card :=
    one_lt_card.mpr ⟨u,mem_compl.mpr (Core.avoid hc.thick hx),v,mem_compl.mpr hv,huv⟩
  have h := Finset.card_add_card_compl C
  exact ⟨by omega,z,hz,hxz,v,hv,he,huv⟩

end Helpers

end

theorem main : H1 → H2 → OMA.R_mse_23945_c2_R1_H1_R1.H2 := by
  intro hpair hlarge V _ hn G H hG _ hd hg _ _ _ _ _ C ht hm _ hs _ hr
  obtain ⟨u,hu,x,hxc,hux,hsingle⟩ := hs
  obtain ⟨hM,hindex,hsize,horbit,_,_⟩ := hr
  have hc : Core G C := ⟨ht,hm⟩
  have hx : LeafAt G u x := hux
  obtain ⟨hbound,z,hz,hxz,v,hv,hzv,huv⟩ := two_sites hc hx hM
  obtain ⟨τ,hτ⟩ := match_deck (by omega) hd
  obtain ⟨K,σ,⟨e⟩,hk,hσ,ha⟩ := hτ.normalize u
  obtain ⟨y,hy⟩ := exists_parent (G := K) (u := u) (by rw [← hσ,← hk.1]; exact hx.deg)
  have hcore := hc.follows ha hx hy
  suffices h : Nonempty (G ≃g K) from ⟨e.comp h.some⟩
  by_contra hno
  have blocked (f : V ≃ V) (hf : Moves G C G C f) (he : f x = y) :
      ∃ i ∈ C, (∃ w ∉ C, G.Adj i w) ∧ i ≠ x ∧ f i ≠ i := by
    by_contra h
    apply hno
    apply ha.extend hu hxc hx hy hsingle hf he
    intro i hi hw hix
    by_contra hfi
    exact h ⟨i,hi,hw,hix,hfi⟩
  have hne : x ≠ y := by
    intro he
    obtain ⟨_,_,_,_,h⟩ := blocked _ (moves_id G C) he
    exact h rfl
  obtain ⟨f,hf,he⟩ := hk.site hc hcore ha hx hy hxc hne hbound
  have hyc : y ∈ C := he ▸ (hf.mem _).mp hxc
  apply hno
  by_cases htwo : Fintype.card V = C.card + 2
  · exact pair_case hpair hG hg hk hc hcore ha hx hy hxc hyc hne hz hxz hv hzv huv htwo hf he blocked
  have hbig : C.card + 3 ≤ Fintype.card V := by omega
  have bare := hk.bare hc hcore ha hx hy hyc hne hsingle hbig
  refine hlarge V G K hG hg C u x y hbig ht hm hu hxc hyc hne hx hy hsingle bare
    (fun _ a _ b => ha _ (mem_univ _) a _ (mem_univ _) b) hM hsize
    ⟨f,⟨hf.mem,hf.adj⟩,he⟩ ?_ hindex ?_ ⟨σ,hσ,?_⟩ (hk.spectrum hc hcore)
  · intro g h hg'
    obtain ⟨i,hi,hw,hi',hgi⟩ := blocked g ⟨h.1,h.2⟩ hg'
    exact ⟨i,mem_filter.mpr ⟨hi,hw⟩,hi',hgi⟩
  · obtain ⟨i,hi,a,ha',b,hb',hab⟩ := horbit.resolve_left htwo
    exact ⟨i,hi,a,b,(mem_filter.mp ha').2,(mem_filter.mp hb').2,hab⟩
  intro w hw
  obtain ⟨g,hg',he',h⟩ := hk.exterior hc hcore ha hu hw
  exact ⟨g,⟨hg'.mem,hg'.adj⟩,he',h⟩

end OMA.R_mse_23945_c2_R1_H1_R1_H2_R1

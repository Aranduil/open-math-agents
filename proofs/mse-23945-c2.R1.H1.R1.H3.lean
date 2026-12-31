import OMAReductions.R_mse_23945_c2_R1_H1_R1
-- Credit: @Qwert-ly

/-!
# Reconstruction at a leaf adjacent to a vertex of degree three

Assume that deletion of the leaf leaves a two-connected graph.
In the absence of a K4 minor, a counterexample must have a triangle
on the support and its two remaining neighbors. All three must have
degree three, and deleting the closed neighborhood of the support
must leave a connected graph.

The proof counts connected subgraphs with one or two specified endpoints.
For a degree difference of one, a count can lose the order of the endpoints
when only one vertex has been omitted. We separate off the first block,
remove a possible terminal path, and determine the attachment in that block.
-/

namespace OMA.LeafPairs
noncomputable section
namespace LeafRec

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1
open scoped Classical

section

open Multiset

open Finset

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S A B : Finset V} {S' A' B' : Finset W} {x y : V} {a b : T}

private structure Maps (G : SimpleGraph V) (S : Finset V) (H : SimpleGraph W) (S' : Finset W)
    (f : V → W) : Prop where
  mem : ∀ i ∈ S, f i ∈ S'
  inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j
  adj : ∀ i ∈ S, ∀ j ∈ S, H.Adj (f i) (f j) ↔ G.Adj i j

end

section

open Finset

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S A B : Finset V} {x y v : V} {a b c : T}

private def nbr (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S A B C D : Finset V}
  {x y z : V} {a b c d : T}

private def Agree (G H : SimpleGraph V) (S : Finset V) (x : V) :=
  ∀ i ∈ S, i ≠ x → ∀ j ∈ S, j ≠ x → (G.Adj i j ↔ H.Adj i j)

private lemma Agree.symm (h : Agree G H S x) : Agree H G S x :=
  fun i hi he j hj he' => (h i hi he j hj he').symm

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

private lemma nbr_all (G : SimpleGraph V) (v : V) :
    (nbr G univ v).card = (G.neighborSet v).ncard := by
  have he : (↑(nbr G univ v) : Set V) = G.neighborSet v := by ext; simp [nbr]
  rw [← he,Set.ncard_coe_finset]

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S A B C D : Finset V}
  {x y z w : V} {a b : T} {p q : V → V} {r s : V → T}

private def Thick (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ x ∈ C, 2 ≤ (nbr G C x).card

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S U A B C D : Finset V}
  {x y v : V} {a b : T} {p q : V → V} {r s : V → T}

private lemma nbr_le (G : SimpleGraph V) (i : V) (hs : C ⊆ S) : nbr G C i ⊆ nbr G S i :=
  Finset.filter_subset_filter _ hs

end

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

variable [Fintype V]

private lemma MatchDeck.moves {σ : V ≃ V} (h : MatchDeck G H σ) (v : V) :
    ∃ f : V ≃ V, Moves G (univ.erase v) H (univ.erase (σ v)) f := by
  obtain ⟨f,hf,ha⟩ := h.2 v
  refine ⟨f,fun i => ?_,fun i hi j hj =>
    ha i (mem_univ _) (mem_erase.mp hi).1 j (mem_univ _) (mem_erase.mp hj).1⟩
  simp [← hf]

end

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

end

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

variable [Fintype V]

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S C A B : Finset V}
  {x y u : V} {f : V ≃ V} {a b : T}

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

private lemma Moves.image (h : Moves G A H B f) : A.image f = B := by
  ext i
  rw [mem_image]
  exact ⟨by rintro ⟨w,hw,rfl⟩; exact (h.mem _).mp hw, fun hi =>
    ⟨f.symm i,(h.mem _).mpr (by simpa),f.apply_symm_apply _⟩⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H K : SimpleGraph V} {σ f g : V ≃ V}
  {S C D A J B : Finset V} {p q : V → V} {r s t : V → T}
  {L : V → Finset V} {i j : V}

private lemma tally_fiber {α : Type} [Fintype α] (P : (V ≃ V) → Prop) (F : (V ≃ V) → α) :
    ∑ a, tally (fun f => P f ∧ F f = a) = tally P := by
  unfold tally
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : P f <;> simp [h,eq_comm]

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f : V ≃ V}
  {C D M N U : Finset V} {p q : V → V} {r s : V → T}
  {x y : V} {a : T}

variable [Fintype V]

private lemma count_pos {P : (V ≃ V) → Prop} (h : 0 < tally P) : ∃ f, P f := by
  by_contra! hn
  simp [tally,hn] at h

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {S A B C D : Finset V}
  {p : V → V} {r : V → T} {f : V ≃ V} {x y z : V} {a : T}

private def Piece (G : SimpleGraph V) (A S : Finset V) :=
  A ⊆ S ∧ ∀ i ∈ A, ∀ j ∈ S, G.Adj i j → j ∈ A

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {S A B C D : Finset V}
  {f g : V ≃ V} {x y z w i j : V} {a b : T}

omit [Fintype V] in
private lemma reflexive (G : SimpleGraph V) (A : Finset V) : Moves G A G A (Equiv.refl V) :=
  ⟨fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {S A B C D : Finset V}
  {p q : V → V} {r s : V → T} {x y v : V} {f σ : V ≃ V}

omit [Fintype V] in
private lemma CopyPart.image (h : CopyPart G S H f) : Moves G S H (S.image f) f :=
  ⟨fun i => by simp,h⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {f σ : V ≃ V}
  {x y u v w : V}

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

end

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

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

omit [Fintype V] in
private lemma mem_stable (he : D.image f = D) (i : V) : i ∈ D ↔ f i ∈ D :=
  ⟨fun hi => he ▸ mem_image_of_mem f hi,fun hi => by
    obtain ⟨j,hj,h'⟩ := mem_image.mp (he.symm ▸ hi : f i ∈ D.image f)
    exact (f.injective h') ▸ hj⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

end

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

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

private lemma Aligned.flip (h : Aligned G H σ U u x) : Aligned H G σ.symm U u x := by
  refine ⟨h.deck.symm,h.leaf',h.leaf,?_,h.agree.symm,σ.symm_apply_eq.mpr h.at_u.symm,
    σ.symm_apply_eq.mpr h.at_x.symm,h.part⟩
  intro i hi
  have hh := h.thick (σ.symm i) (by rw [Ne,Equiv.symm_apply_eq,h.at_u]; exact hi)
  rwa [h.deck.1,σ.apply_symm_apply] at hh

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

private lemma outside_connected :
    {i : V | i ≠ u ∧ i ≠ x} = (↑(((univ : Finset V).erase u).erase x) : Set V) := by
  ext
  simp

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b : V}

private lemma total_neighbors (G : SimpleGraph V) (A : Finset V) (i : V) :
    (nbr G A i).card + (nbr G Aᶜ i).card = (G.neighborSet i).ncard := by
  have he : nbr G A i ∪ nbr G Aᶜ i = nbr G univ i := by
    ext v
    simp only [nbr,mem_union,mem_filter,mem_compl,mem_univ]
    tauto
  have hd : Disjoint (nbr G A i) (nbr G Aᶜ i) :=
    disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint hd,he,nbr_all]

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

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

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c : V}

omit [Fintype V] in
private lemma linked_one (G : SimpleGraph V) (i : V) : Linked G {i} := by
  intro P j hj hj' _ k hk
  rwa [mem_singleton.mp hk,← mem_singleton.mp hj]

omit [Fintype V] in
private lemma linked_pair (ha : G.Adj x y) : Linked G {x,y} :=
  (linked_one G y).insert_vertex (mem_singleton_self _) ha.symm

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {S : Finset V} {K : SimpleGraph V} {e : V ≃ V}

omit [Fintype V] in
private lemma image_test (f : V ≃ V) (A : Finset V) (i : V) : f i ∈ A.image f ↔ i ∈ A := by simp

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private lemma Linked.join_at (h : Linked G A) (k : Linked G B) (hi : i ∈ A) (hj : i ∈ B) :
    Linked G (A ∪ B) := by
  intro p x hx hp hs y hy
  have ha := fun j (hj : j ∈ A) => h p j hj
  have hb := fun j (hj : j ∈ B) => k p j hj
  have sa : ∀ j ∈ A, ∀ l ∈ A, G.Adj j l → p j → p l :=
    fun _ hj _ hl => hs _ (mem_union_left _ hj) _ (mem_union_left _ hl)
  have sb : ∀ j ∈ B, ∀ l ∈ B, G.Adj j l → p j → p l :=
    fun _ hj _ hl => hs _ (mem_union_right _ hj) _ (mem_union_right _ hl)
  have hc : p i := (mem_union.mp hx).elim (fun hx => ha _ hx hp sa _ hi)
    (fun hx => hb _ hx hp sb _ hj)
  exact (mem_union.mp hy).elim (ha _ hi hc sa _) (hb _ hj hc sb _)

private structure Route (G : SimpleGraph V) (U P : Finset V) (a b : V) : Prop where
  sub : P ⊆ U
  path : MinimalLink G P a b
  least : ∀ S ⊆ U, Linked G S → a ∈ S → b ∈ S → P.card ≤ S.card

private lemma choose_route (hl : Linked G U) (ha : a ∈ U) (hb : b ∈ U) :
    ∃ P, Route G U P a b := by
  let S := U.powerset.filter (fun A => Linked G A ∧ a ∈ A ∧ b ∈ A)
  have ht : U ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),hl,ha,hb⟩
  obtain ⟨P,hp,hm⟩ := exists_min_image S Finset.card ⟨_,ht⟩
  obtain ⟨hp,h₁,h₂,h₃⟩ := mem_filter.mp hp
  have hs := mem_powerset.mp hp
  have h (A) (ha : A ⊆ U) (hl : Linked G A) (hi : a ∈ A) (hj : b ∈ A) :=
    hm A (mem_filter.mpr ⟨mem_powerset.mpr ha,hl,hi,hj⟩)
  exact ⟨P,hs,⟨h₁,h₂,h₃,fun B hh ha hb hl =>
    (card_lt_card hh).not_ge (h B (hh.1.trans hs) hl ha hb)⟩,h⟩

private lemma Route.rev (h : Route G U P a b) : Route G U P b a :=
  ⟨h.sub,⟨h.path.1,h.path.2.2.1,h.path.2.1,fun S hs ha hb =>
    h.path.2.2.2 S hs hb ha⟩,fun _ hs hl hb ha => h.least _ hs hl ha hb⟩

private structure Passage (G : SimpleGraph V) (S : Finset V) (H : SimpleGraph V)
    (T : Finset V) (a b c d : V) (f : V ≃ V) : Prop where
  copy : CopyPart G S H f
  sub : ∀ i ∈ S, f i ∈ T
  left : f a = c
  right : f b = d

private lemma Passage.rev (h : Passage G S H T a b c d f) :
    Passage G S H T b a d c f := ⟨h.copy,h.sub,h.right,h.left⟩

private lemma Passage.part (h : Passage G S H T a b c d f) (hp : P ⊆ S) :
    Passage G P H T a b c d f :=
  ⟨fun _ hi _ hj => h.copy _ (hp hi) _ (hp hj),fun _ hi => h.sub _ (hp hi),h.left,h.right⟩

private lemma Passage.into (h : Passage G S H T a b c d f) (hp : P ⊆ S) : P.image f ⊆ T := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h.sub _ (hp hj)

private lemma Passage.along (h : Passage G S H T a b c d f) (hp : P ⊆ S) (hl : Linked G P) :
    Linked H (P.image f) :=
  (h.copy.image.part hp).linked_part hl

private lemma Passage.via (h : Passage G S H T a b c d f) (hz : Between H T z c d)
    (hp : P ⊆ S) (hl : Linked G P) (ha : a ∈ P) (hb : b ∈ P) : f.symm z ∈ P := by
  have hh := hz _ (h.into hp) (h.along hp hl)
    (h.left ▸ mem_image_of_mem f ha) (h.right ▸ mem_image_of_mem f hb)
  exact (image_test f P _).mp (by rwa [f.apply_symm_apply])

private lemma Route.no_cross (_h : Route G U P a b) (q : Route H T Q c d)
    (hs : P.card = Q.card) (hf : Passage G P H T a b c d f)
    (hg : Passage G P H T a b c d g) (_hi : i ∈ P) (_hj : j ∈ P)
    (he : f i = g j) (ht : SplitAt G P a b i j) : False := by
  obtain ⟨A,B,hA,hB,hd,hl,hr,ha,hb,hi,hj,_⟩ := ht
  have hx := (hf.along hA hl).join_at (hg.along hB hr) (mem_image_of_mem f hi)
    (show f i ∈ B.image g from he.symm ▸ mem_image_of_mem g hj)
  have h₁ := q.least _ (union_subset (hf.into hA) (hg.into hB)) hx
      (mem_union_left _ (hf.left ▸ mem_image_of_mem f ha))
      (mem_union_right _ (hg.right ▸ mem_image_of_mem g hb))
  have h₂ := card_le_card (union_subset hA hB)
  rw [card_union_of_disjoint hd] at h₂
  have h₃ := card_union_add_card_inter (A.image f) (B.image g)
  rw [card_image_of_injective _ f.injective,card_image_of_injective _ g.injective] at h₃
  have h₄ : 0 < (A.image f ∩ B.image g).card := card_pos.mpr
    ⟨_,mem_inter.mpr ⟨mem_image_of_mem f hi,he.symm ▸ mem_image_of_mem g hj⟩⟩
  omega

/-- Shortest paths identify preimages of every common vertex, even
when the images of the paths differ. -/
private lemma Route.rigid (h : Route G U P a b) (q : Route H T Q c d)
    (hs : P.card = Q.card) (hf : Passage G P H T a b c d f)
    (hg : Passage G P H T a b c d g) (hi : i ∈ P) (hj : j ∈ P)
    (he : f i = g j) : i = j := by
  by_contra hn
  rcases h.path.split hi hj hn with h'|h'
  · exact h.no_cross q hs hf hg hi hj he h'
  exact h.no_cross q hs hg hf hj hi he.symm h'

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private lemma MinimalLink.tip_degree (h : MinimalLink G P a b) : (nbr G P b).card ≤ 1 := by
  have step (i j : V) (hi : G.Adj b i) (hj : G.Adj b j) (hs : SplitAt G P a b i j) :
      False := by
    obtain ⟨A,B,ha,hB,hd,hl,_,ha',_,hi',hj',_⟩ := hs
    have ht : insert b A ⊂ P := ⟨insert_subset h.2.2.1 ha,fun he =>
      disjoint_left.mp hd ((mem_insert.mp (he (hB hj'))).resolve_left hj.ne') hj'⟩
    exact h.2.2.2 _ ht (mem_insert_of_mem ha') (mem_insert_self _ _) (hl.insert_vertex hi' hi.symm)
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  by_contra hn
  exact (h.split hi hj hn).elim (step i j hi' hj') (step j i hj' hi')

private def SafePair (G : SimpleGraph V) (S : Finset V) (a b : V) :=
  a ∈ S ∧ b ∈ S ∧ ∀ i ∈ S, i ≠ a → i ≠ b → 2 ≤ (nbr G S i).card

private def Trials (G : SimpleGraph V) (U L R : Finset V) (H : SimpleGraph V) (T : Finset V)
    (a b c d : V) :=
  ∀ P, Route G U P a b → (∃ f, Passage G (P ∪ L) H T a b c d f) ∧
    ∃ g, Passage G (P ∪ R) H T a b c d g

private lemma SafePair.rev (h : SafePair G S a b) : SafePair G S b a :=
  ⟨h.2.1,h.1,fun _ hi hb ha => h.2.2 _ hi ha hb⟩

private lemma Trials.rev (h : Trials G U L R H T a b c d) : Trials G U R L H T b a d c := by
  intro P p
  obtain ⟨⟨f,hf⟩,g,hg⟩ := h _ p.rev
  exact ⟨⟨g,hg.rev⟩,f,hf.rev⟩

private lemma Route.safe (h : Route G U P a b) : SafePair G P a b :=
  ⟨h.path.2.1,h.path.2.2.1,fun _ hi => h.path.deg hi⟩

private lemma Route.compare (h : Route G U P a b)
    (q : Route H T Q c d) (ha : Trials G U L R H T a b c d) : Q.card ≤ P.card := by
  obtain ⟨f,hf⟩ := (ha _ h).1
  have h₀ : P ⊆ P ∪ L := subset_union_left
  have ht := q.least _ (hf.into h₀) (hf.along h₀ h.path.1)
    (hf.left ▸ mem_image_of_mem f h.safe.1) (hf.right ▸ mem_image_of_mem f h.safe.2.1)
  rwa [card_image_of_injective _ f.injective] at ht

private lemma Route.carry (h : Route G U P a b) (q : Route H T Q c d)
    (he : P.card = Q.card) (hf : Passage G P H T a b c d f) :
    Route H T (P.image f) c d := by
  have h₀ := Finset.Subset.refl P
  have h₁ := hf.into h₀
  have h₂ : (P.image f).card = Q.card := (card_image_of_injective _ f.injective).trans he
  have least (A) (ha : A ⊆ T) (hl : Linked H A) (hc : c ∈ A) (hd : d ∈ A) :
      (P.image f).card ≤ A.card := h₂ ▸ q.least _ ha hl hc hd
  refine ⟨h₁,⟨hf.along h₀ h.path.1,hf.left ▸ mem_image_of_mem f h.safe.1,
    hf.right ▸ mem_image_of_mem f h.safe.2.1,?_⟩,least⟩
  exact fun A ha hc hd hl => (card_lt_card ha).not_ge (least A (ha.1.trans h₁) hl hc hd)

private structure Divide (G : SimpleGraph V) (U L R : Finset V) (a b z : V) : Prop where
  mid : z ∈ U
  left : Piece G L (U.erase z)
  right : Piece G R (U.erase z)
  start : a ∈ L
  finish : b ∈ R
  sep : Disjoint L R
  all : ∀ i ∈ U, i = z ∨ i ∈ L ∨ i ∈ R

private lemma Divide.rev (h : Divide G U L R a b z) : Divide G U R L b a z :=
  ⟨h.mid,h.right,h.left,h.finish,h.start,h.sep.symm,fun i hi => by
    exact (h.all i hi).imp_right or_comm.mp⟩

private lemma Divide.at_left (h : Divide G U L R a b z) : a ∈ U ∧ a ≠ z :=
  (mem_erase.mp (h.left.1 h.start)).symm

private lemma Divide.not_left (h : Divide G U L R a b z) : b ∉ L :=
  fun h' => disjoint_left.mp h.sep h' h.finish

private lemma Divide.pass (h : Divide G U L R a b z) : Between G U z a b := by
  intro S hs hl ha hb
  by_contra hn
  exact h.not_left ((hl.within h.left (fun _ hi => mem_erase.mpr
    ⟨fun e => hn (e ▸ hi),hs hi⟩) ha h.start) hb)

private lemma Divide.panel (h : Divide G U L R a b z) (p : Route G U P a b) (hg : Thick G U) :
    P ∪ L ⊂ U ∧ SafePair G (P ∪ L) a b := by
  have hz := h.pass _ p.sub p.path.1 p.safe.1 p.safe.2.1
  have hs := h.left.1.trans (erase_subset _ _)
  refine ⟨⟨union_subset p.sub hs,fun he => ?_⟩,
    mem_union_left _ p.safe.1,mem_union_left _ p.safe.2.1,?_⟩
  · have h₁ : nbr G U b ⊆ nbr G P b := by
      intro j hj
      obtain ⟨hj,hbj⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨(mem_union.mp (he hj)).resolve_right (fun hj' => ?_),hbj⟩
      exact disjoint_left.mp h.sep hj' (h.right.2 _ h.finish _ (h.left.1 hj') hbj)
    exact p.path.tip_degree.not_gt ((hg _ h.rev.at_left.1).trans (card_le_card h₁))
  intro i hi ha hb
  rcases mem_union.mp hi with hi|hi
  · exact (p.safe.2.2 _ hi ha hb).trans (card_le_card (nbr_le _ _ subset_union_left))
  have h₁ : nbr G U i ⊆ nbr G (P ∪ L) i := by
    intro j hj
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨?_,ha⟩
    by_cases he : j = z
    · exact mem_union_left _ (he.symm ▸ hz)
    exact mem_union_right _ (h.left.2 _ hi _ (mem_erase.mpr ⟨he,hj⟩) ha)
  exact (hg _ (hs hi)).trans (card_le_card h₁)

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private lemma Piece.trim (hp : Piece G L (U.erase z)) (hs : S ⊆ U) (hl : Linked G S)
    (hz : z ∈ S) : Linked G (S \ L) := by
  have hh : Piece G (S ∩ L) (S.erase z) := by
    constructor
    · intro i hi
      exact mem_erase.mpr ⟨(mem_erase.mp (hp.1 (mem_inter.mp hi).2)).1,(mem_inter.mp hi).1⟩
    intro i hi j hj he
    obtain ⟨hj',hj⟩ := mem_erase.mp hj
    exact mem_inter.mpr ⟨hj,hp.2 _ (mem_inter.mp hi).2 _ (mem_erase.mpr ⟨hj',hs hj⟩) he⟩
  have ht : S \ (S ∩ L) = S \ L := by ext; simp
  rw [← ht]
  exact hl.remainder hz hh

private lemma Divide.extend_left (h : Divide G U L R a b z) (p : Route G U P a b)
    (hh : Between G (P ∪ L) w a b) (hw : w ∈ L) :
    Between G U w a b := by
  intro S hs hl ha hb
  have hz := h.pass _ hs hl ha hb
  have hz' := h.pass _ p.sub p.path.1 p.safe.1 p.safe.2.1
  have h₁ := h.right.trim hs hl hz
  have h₂ := h.left.trim p.sub p.path.1 hz'
  have h₃ := h₁.join_at h₂ (mem_sdiff.mpr ⟨hz,fun he => (mem_erase.mp
      (h.right.1 he)).1 rfl⟩) (mem_sdiff.mpr ⟨hz',fun he => (mem_erase.mp (h.left.1 he)).1 rfl⟩)
  have h₄ : S \ R ∪ P \ L ⊆ P ∪ L := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      rcases h.all _ (hs hi) with rfl|h'|h'
      · exact mem_union_left _ hz'
      · exact mem_union_right _ h'
      exact (hi' h').elim
    exact mem_union_left _ (mem_sdiff.mp hi).1
  have h₅ := hh _ h₄ h₃
    (mem_union_left _ (mem_sdiff.mpr ⟨ha,h.rev.not_left⟩))
    (mem_union_right _ (mem_sdiff.mpr ⟨p.safe.2.1,h.not_left⟩))
  rcases mem_union.mp h₅ with ht|ht
  · exact (mem_sdiff.mp ht).1
  exact ((mem_sdiff.mp ht).2 hw).elim

private lemma Route.common (p : Route G U P a b) (q : Route H T Q c d)
    (he : P.card = Q.card) (hf : Passage G P H T a b c d f)
    (hz : Between H T z c d) (hg : Passage G S H T a b c d g) (hs : P ⊆ S) :
    Between G S (f.symm z) a b := by
  have h₁ := hf.via hz (Finset.Subset.refl P) p.path.1 p.safe.1 p.safe.2.1
  have h₂ := hg.via hz hs p.path.1 p.safe.1 p.safe.2.1
  have hh := p.rigid q he hf (hg.part hs) h₁ h₂
    ((f.apply_symm_apply z).trans (g.apply_symm_apply _).symm)
  rw [hh]
  exact fun _ hs hl => hg.via hz hs hl

/-- A separator between ordered terminals transfers through proper
probes. The probes keep the entire left or the entire right side, and
use a shortest path to reach the other terminal. -/
private lemma Divide.transfer (h : Divide G U L R a b z)
    (p : Route G U P a b) (q : Route H T Q c d) (he : P.card = Q.card)
    (hf : Passage G P H T a b c d f) (hw : Between H T w c d)
    (ha : Trials G U L R H T a b c d) :
    Between G U (f.symm w) a b := by
  have step {A B : Finset V} {i j k l : V} (h : Divide G U A B i j z)
      (p : Route G U P i j) (q : Route H T Q k l)
      (hf : Passage G P H T i j k l f) (hw : Between H T w k l)
      (ha : Trials G U A B H T i j k l) (hh : f.symm w ∈ A) :
      Between G U (f.symm w) i j := by
    obtain ⟨g,h₃⟩ := (ha _ p).1
    exact h.extend_left p (p.common q he hf hw h₃ subset_union_left) hh
  have h₀ := hf.via hw (Finset.Subset.refl P) p.path.1 p.safe.1 p.safe.2.1
  rcases h.all _ (p.sub h₀) with h'|h'|h'
  · rw [h']
    exact h.pass
  · exact step h p q hf hw ha h'
  exact (step h.rev p.rev q.rev hf.rev hw.rev ha.rev h').rev

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private lemma Maps.complete {t : V → V} (h : Maps G U H T t) (he : U.card = T.card) :
    ∃ f, Moves G U H T f ∧ ∀ i ∈ U, f i = t i := by
  obtain ⟨e,he'⟩ := restrict_perm t h.inj
  have ht : U.image e = T := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [he' _ hj]
      exact h.mem _ hj
    rw [card_image_of_injective _ e.injective,he]
  refine ⟨e,⟨fun i => by rw [← ht,image_test],?_⟩,he'⟩
  intro i hi j hj
  rw [he' _ hi,he' _ hj]
  exact (h.adj _ hi _ hj).symm

private lemma Between.split (h : Between G U z a b) (hz : z ∈ U)
    (ha : a ∈ U) (hb : b ∈ U) (ha' : a ≠ z) (hb' : b ≠ z) :
    ∃ L R, Divide G U L R a b z := by
  obtain ⟨L,hL,hl,hp⟩ := component_at G (mem_erase.mpr ⟨ha',ha⟩)
  have hn : b ∉ L := fun h' => (mem_erase.mp
    (hp.1 (h _ (hp.1.trans (erase_subset _ _)) hl hL h'))).1 rfl
  refine ⟨L,U.erase z \ L,hz,hp,hp.inverse,hL,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb',hb⟩,hn⟩,
    disjoint_sdiff,?_⟩
  intro i hi
  by_cases hi' : i = z
  · exact .inl hi'
  by_cases hi'' : i ∈ L
  · exact .inr (.inl hi'')
  exact .inr (.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hi',hi⟩,hi''⟩))

private lemma Divide.lean_left (h : Divide G U L R a b z) (hl : Linked G L)
    (k : Divide H T A B c d w) (hf : Passage G S H T a b c d f)
    (hs : L ⊆ S) (hz : f z = w) : ∀ i ∈ L, f i ∈ A := by
  have he : L.image f ⊆ T.erase w := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨by rw [← hz]; exact f.injective.ne (mem_erase.mp (h.left.1 hj)).1,
      hf.sub _ (hs hj)⟩
  have ha := (hf.along hs hl).within k.left he (hf.left ▸ mem_image_of_mem f h.start) k.start
  exact fun _ hi => ha (mem_image_of_mem _ hi)

private lemma Divide.no_edge (h : Divide G U L R a b z) (hi : i ∈ L) (hj : j ∈ R) : ¬ G.Adj i j :=
  fun he => disjoint_left.mp h.sep (h.left.2 _ hi _ (h.right.1 hj) he) hj

private lemma Divide.weld (h : Divide G U L R a b z) (hl : Linked G L) (hr : Linked G R)
    (k : Divide H T A B c d w) (he : U.card = T.card) (hz : z ∈ P)
    (hf : Passage G (P ∪ L) H T a b c d f) (hg : Passage G (P ∪ R) H T a b c d g)
    (hfz : f z = w) (hgz : g z = w) :
    ∃ f, Moves G U H T f ∧ f a = c ∧ f b = d := by
  let t := fun i => if i ∈ R then g i else f i
  have hf' := h.lean_left hl k hf subset_union_right hfz
  have hg' := h.rev.lean_left hr k.rev hg.rev subset_union_right hgz
  have h₁ (i) (hi : i ∈ U) (hi' : i ∉ R) :
      t i = f i ∧ i ∈ P ∪ L ∧ f i ∉ B := by
    refine ⟨if_neg hi',?_⟩
    rcases h.all _ hi with rfl|hi|hi
    · exact ⟨mem_union_left _ hz,fun he => (mem_erase.mp (k.right.1 he)).1 hfz⟩
    · exact ⟨mem_union_right _ hi,disjoint_left.mp k.sep (hf' _ hi)⟩
    contradiction
  have h₂ (i) (hi : i ∈ R) : t i = g i ∧ i ∈ P ∪ R ∧ g i ∈ B :=
    ⟨if_pos hi,mem_union_right _ hi,hg' _ hi⟩
  have hcross (i) (hi : i ∈ U) (hi' : i ∉ R) (j) (hj : j ∈ R) :
      H.Adj (t i) (t j) ↔ G.Adj i j := by
    rw [(h₁ _ hi hi').1,(h₂ _ hj).1]
    rcases h.all _ hi with rfl|hi|hi
    · rw [hfz,← hgz]
      exact (hg.copy _ (mem_union_left _ hz) _ (h₂ _ hj).2.1).symm
    · exact iff_of_false (k.no_edge (hf' _ hi) (hg' _ hj)) (h.no_edge hi hj)
    contradiction
  have ht : Maps G U H T t := by
    constructor
    · intro i hi
      by_cases h' : i ∈ R
      · rw [(h₂ _ h').1]
        exact hg.sub _ (h₂ _ h').2.1
      rw [(h₁ _ hi h').1]
      exact hf.sub _ (h₁ _ hi h').2.1
    · intro i hi j hj he
      by_cases hi' : i ∈ R
      · rw [(h₂ _ hi').1] at he
        by_cases hj' : j ∈ R
        · exact g.injective (he.trans (h₂ _ hj').1)
        exact ((h₁ _ hj hj').2.2 ((he.trans (h₁ _ hj hj').1) ▸ hg' _ hi')).elim
      rw [(h₁ _ hi hi').1] at he
      by_cases hj' : j ∈ R
      · exact ((h₁ _ hi hi').2.2 ((he.trans (h₂ _ hj').1).symm ▸ hg' _ hj')).elim
      exact f.injective (he.trans (h₁ _ hj hj').1)
    · intro i hi j hj
      by_cases hi' : i ∈ R
      · by_cases hj' : j ∈ R
        · rw [(h₂ _ hi').1,(h₂ _ hj').1]
          exact (hg.copy _ (h₂ _ hi').2.1 _ (h₂ _ hj').2.1).symm
        rw [H.adj_comm,G.adj_comm]
        exact hcross _ hj hj' _ hi'
      by_cases hj' : j ∈ R
      · exact hcross _ hi hi' _ hj'
      rw [(h₁ _ hi hi').1,(h₁ _ hj hj').1]
      exact (hf.copy _ (h₁ _ hi hi').2.1 _ (h₁ _ hj hj').2.1).symm
  obtain ⟨e,he,he'⟩ := ht.complete he
  exact ⟨e,he,(he' _ h.at_left.1).trans (((h₁ _ h.at_left.1 h.rev.not_left).1).trans hf.left),
    (he' _ h.rev.at_left.1).trans ((h₂ _ h.finish).1.trans hg.right)⟩

private lemma Passage.back (h : Passage G P H T a b c d f) (hs : P ⊆ U) :
    Passage H (P.image f) G U c d a b f.symm := by
  have h₁ := h.copy.image.inverse
  exact ⟨h₁.adj,fun _ hi => hs ((h₁.mem _).mp hi), f.symm_apply_eq.mpr h.left.symm,
    f.symm_apply_eq.mpr h.right.symm⟩

/-- Ordered reconstruction at a separating vertex. The two sides at
the first separator must be connected. In the comparison graph any
internal separator suffices. -/
private lemma Divide.recover (h : Divide G U L R a b z) (hl : Linked G L)
    (hr : Linked G R) (k : Divide H T A B c d w)
    (he : U.card = T.card) (hU : Linked G U) (hT : Linked H T)
    (ha : Trials G U L R H T a b c d) (hb : Trials H T A B G U c d a b) :
    ∃ f, Moves G U H T f ∧ f a = c ∧ f b = d := by
  obtain ⟨P,p⟩ := choose_route hU h.at_left.1 h.rev.at_left.1
  obtain ⟨Q,q⟩ := choose_route hT k.at_left.1 k.rev.at_left.1
  have ht := le_antisymm (q.compare p hb) (p.compare q ha)
  obtain ⟨e,he₀⟩ := (ha _ p).1
  have he' := he₀.part (show P ⊆ P ∪ L from subset_union_left)
  have q' := p.carry q ht he'
  have hz := h.pass _ p.sub p.path.1 p.safe.1 p.safe.2.1
  have hw : Between H T (e z) c d := k.transfer q' p (card_image_of_injective _ e.injective)
    (he'.back p.sub) h.pass hb
  obtain ⟨C,D,hk⟩ := hw.split (he'.sub _ hz) k.at_left.1 k.rev.at_left.1
    (by rw [← he'.left]; exact e.injective.ne h.at_left.2)
    (by rw [← he'.right]; exact e.injective.ne h.rev.at_left.2)
  have same {S} {f : V ≃ V} (hs : P ⊆ S) (hf : Passage G S H T a b c d f) : f z = e z := by
    have h' := hf.via hw hs p.path.1 p.safe.1 p.safe.2.1
    have h₁ := p.rigid q ht he' (hf.part hs) hz h' (f.apply_symm_apply _).symm
    exact (congrArg f h₁).trans (f.apply_symm_apply _)
  obtain ⟨⟨f,hf⟩,g,hg⟩ := ha _ p
  exact h.weld hl hr hk he hz hf hg (same subset_union_left hf) (same subset_union_left hg)

/-- If a two-terminal piece has an internal cut splitting it in
two and every proper admissible probe can be reversed inside the piece,
then its terminals can be interchanged by an automorphism. -/
private lemma Divide.reflect (h : Divide G U L R a b z) (hl : Linked G L)
    (hr : Linked G R) (hU : Linked G U)
    (ha : Trials G U L R G U a b b a) :
    ∃ f, Moves G U G U f ∧ f a = b ∧ f b = a :=
  h.recover hl hr h.rev rfl hU hU ha ha.rev

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {t e k l m : V ≃ V} {P Q S T : Finset V}

private def Beam (G : SimpleGraph V) (x : V) (P : Finset V) (H : SimpleGraph V) (e : V ≃ V) :=
  fun f : V ≃ V => CopyPart G (shell G x ∪ P) H f ∧ ∀ i ∈ shell G x, f i = e i

private def ApartOn (W : Finset V) (f g : V ≃ V) := ∃ i ∈ W, f i ≠ g i

private lemma Poles.classify (hk : Poles G H u x k) (hl : Poles G H u x l)
    (hg : LeafAt G u x) (hh : LeafAt H u x) (hd : (G.neighborSet x).ncard = 3)
    (hd' : (H.neighborSet x).ncard = 3) (hn : ApartOn (shell G x) k l)
    (ha : Fan G (shell G x ∪ P) x)
    (hf : pointed (CopyPart G (shell G x ∪ P) H) u u f) :
    Beam G x P H k f ∨ Beam G x P H l f := by
  have hv := (hf.1 _ (mem_union_left _ hg.shell) _ (mem_union_left _ (shell_center _ _))).mp hg.edge
  rw [hf.2,hh] at hv
  have hp : Poles G H u x f := ⟨hf.1.shell_map ha hv (hd.trans hd'.symm),hf.2,hv⟩
  rcases hp.binary hk hl hg hh hd hd' with h|h|h
  · exact .inl ⟨hf.1,h⟩
  · exact .inr ⟨hf.1,h⟩
  obtain ⟨i,hi,hne⟩ := hn
  exact (hne (h _ hi)).elim

private lemma Beam.common (hp : Beam G x P H k f) (hq : Beam G x Q H k (e.trans f))
    (i) (hi : i ∈ shell G x) : e i = i :=
  f.injective ((hq.2 _ hi).trans (hp.2 _ hi).symm)

private lemma beam_join (hk : Poles G H u x k) (hl : Poles G H u x l)
    (hg : LeafAt G u x) (hh : LeafAt H u x) (hd : (G.neighborSet x).ncard = 3)
    (hd' : (H.neighborSet x).ncard = 3) (hn : ApartOn (shell G x) k l)
    (ha : Fan G (shell G x ∪ P) x) (e : V ≃ V) :
    tally (fun f => Beam G x P H k f ∧ Beam G x Q H k (e.trans f)) +
    tally (fun f => Beam G x P H l f ∧ Beam G x Q H l (e.trans f)) =
    if ∀ i ∈ shell G x, e i = i then
      tally (Duo G (shell G x ∪ P) (shell G x ∪ Q) u H u e) else 0 := by
  split
  swap
  · rename_i he
    have hz (t : V ≃ V) : tally (fun f => Beam G x P H t f ∧ Beam G x Q H t (e.trans f)) = 0 :=
      sum_eq_zero fun _ _ => if_neg (fun h => he (h.1.common h.2))
    rw [hz,hz,add_zero]
  rename_i he
  unfold tally
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  let M := Duo G (shell G x ∪ P) (shell G x ∪ Q) u H u e
  let E := fun t => Beam G x P H t f ∧ Beam G x Q H t (e.trans f)
  have toD (t) (ht : Poles G H u x t) (h : E t) : M f :=
    ⟨⟨h.1.1,(h.1.2 _ hg.shell).trans ht.2.1⟩,h.2.1,(h.2.2 _ hg.shell).trans ht.2.1⟩
  have orE (h : M f) : E k ∨ E l := by
    have step (t) (ht : Beam G x P H t f) : E t :=
      ⟨ht,h.2.1,fun i hi => by rw [Equiv.trans_apply,he _ hi,ht.2 _ hi]⟩
    exact (hk.classify hl hg hh hd hd' hn ha h.1).imp (step k) (step l)
  change @ite ℕ (E k) (Classical.propDecidable _) 1 0 +
    @ite ℕ (E l) (Classical.propDecidable _) 1 0 = @ite ℕ (M f) (Classical.propDecidable _) 1 0
  by_cases h : E k
  · have h' : ¬ E l := by
      intro h'
      obtain ⟨i,hi,hne⟩ := hn
      exact hne ((h.1.2 _ hi).symm.trans (h'.1.2 _ hi))
    rw [if_pos h,if_neg h',if_pos (toD _ hk h),add_zero]
  rw [if_neg h,zero_add]
  have he' : E l ↔ M f := ⟨toD _ hl,fun hh => (orE hh).resolve_left h⟩
  simp only [he']

private lemma small_join (hs : P.card + Q.card < (shell G x)ᶜ.card)
    (he : ∀ i ∈ shell G x, e i = i) :
    (shell G x ∪ P) ∪ (shell G x ∪ Q).image e ≠ univ := by
  intro h
  have h₁ : (shell G x)ᶜ ⊆ P ∪ Q.image e := by
    intro i hi
    have h₂ := mem_compl.mp hi
    rcases mem_union.mp (h.symm ▸ mem_univ i : i ∈ shell G x ∪ P ∪ (shell G x ∪ Q).image e)
      with hi'|hi'
    · exact mem_union_left _ ((mem_union.mp hi').resolve_left h₂)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    exact mem_union_right _ (mem_image_of_mem e ((mem_union.mp hj).resolve_left
      (fun hj => h₂ ((he _ hj).symm ▸ hj))))
  have h₃ := (card_le_card h₁).trans (card_union_le _ _)
  rw [card_image_of_injective _ e.injective] at h₃
  exact hs.not_ge h₃

private lemma Aligned.beam_pair (h : Aligned G H σ U u x)
    (hd : (G.neighborSet x).ncard = 3) (hk : Poles G H u x k) (hl : Poles G H u x l)
    (hn : ApartOn (shell G x) k l)
    (he : Poles G G u x e) (he' : ApartOn (shell G x) (Equiv.refl _) e)
    (ha : Fan G (shell G x ∪ P) x)
    (hp : Sound G (shell G x ∪ P) u) (hq : Sound G (shell G x ∪ Q) u)
    (hs : P.card + Q.card < (shell G x)ᶜ.card) :
    let J := fun K t => tally (Beam G x P K t) * tally (Beam G x Q K t)
    J G (Equiv.refl _) + J G e = J H k + J H l := by
  intro J
  have hid : Poles G G u x (Equiv.refl V) := ⟨reflexive _ _,rfl,rfl⟩
  have hd' := h.disc.symm.trans hd
  unfold J
  rw [← convolution,← convolution,← convolution,← convolution,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  rw [beam_join hid he h.leaf h.leaf hd hd he' ha,
    beam_join hk hl h.leaf h.leaf' hd hd' hn ha]
  split
  · rename_i hg
    have hh := h.deck.duo h.leaf.deg hp hq (small_join hs hg)
    rwa [h.at_u] at hh
  rfl

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {t e k l m : V ≃ V} {P Q S T : Finset V}

private def rays (G : SimpleGraph V) (x : V) (P : Finset V) (H : SimpleGraph V)
    (A : Finset V) (e : V ≃ V) :=
  tally (fun f => Beam G x P H e f ∧ P.image f ⊆ A)

private lemma rays_move (hm : CopyPart G (shell G x ∪ A) H m)
    (he : Poles G G u x e) (hk : ∀ i ∈ shell G x, m (e i) = k i) :
    rays G x P G A e = rays G x P H (A.image m) k := by
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun g => g.trans m,fun g => g.trans m.symm,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro f
  have ht : P.image (E f) ⊆ A.image m ↔ P.image f ⊆ A := by
    have hi : P.image (E f) = (P.image f).image m := by rw [image_image]; rfl
    rw [hi]
    exact ⟨fun h i hi => (image_test m A _).mp (h (mem_image_of_mem _ hi)),
      fun h => image_mono m h⟩
  have hf : (∀ i ∈ shell G x, E f i = k i) ↔ ∀ i ∈ shell G x, f i = e i := by
    change (∀ i ∈ shell G x, m (f i) = k i) ↔ _
    exact ⟨fun h i hi => m.injective ((h _ hi).trans (hk _ hi).symm),
      fun h i hi => (congrArg m (h _ hi)).trans (hk _ hi)⟩
  unfold Beam
  rw [ht,hf]
  by_cases hs : P.image f ⊆ A
  swap
  · simp [hs]
  by_cases hw : ∀ i ∈ shell G x, f i = e i
  swap
  · simp [hw]
  have h₁ (i) (hi : i ∈ shell G x ∪ P) : f i ∈ shell G x ∪ A := by
    rcases mem_union.mp hi with hi|hi
    · rw [hw _ hi]
      exact mem_union_left _ ((he.1.mem _).mp hi)
    exact mem_union_right _ (hs (mem_image_of_mem _ hi))
  refine and_congr (and_congr ?_ Iff.rfl) Iff.rfl
  exact ⟨fun h i hi j hj => (h _ hi _ hj).trans (hm _ (h₁ _ hi) _ (h₁ _ hj)),
    fun h i hi j hj => (h _ hi _ hj).trans (hm _ (h₁ _ hi) _ (h₁ _ hj)).symm⟩

private lemma Beam.shell_mem (h : Beam G x P H e f) (he : Poles G H u x e) (i) :
    i ∈ shell G x ↔ f i ∈ shell H x := by
  have h' : (shell G x).image f = shell H x := (image_congr h.2).trans he.1.image
  rw [← h',image_test]

private structure LitPiece (G : SimpleGraph V) (u x : V) (P : Finset V) : Prop where
  sub : P ⊆ (shell G x)ᶜ
  live : P.Nonempty
  conn : Linked G P
  high : Sound G (shell G x ∪ P) u

private lemma LitPiece.fan (h : LitPiece G u x P) (hu : LeafAt G u x) : Fan G (shell G x ∪ P) x := by
  refine ⟨mem_union_left _ (shell_center _ _),
    fun _ hi => mem_union_left _ (shell_mem.mpr (.inr hi)),?_⟩
  exact fun _ hi hn => h.high.2 _ hi (fun hh => hn (hh.symm ▸ hu.edge.symm))

private lemma LitPiece.rays_add (h : LitPiece G u x P) (he : Poles G H u x e)
    (ha : Piece H A (shell H x)ᶜ) (ht : (shell H x)ᶜ \ A = B) :
    tally (Beam G x P H e) = rays G x P H A e + rays G x P H B e := by
  unfold rays tally
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : Beam G x P H e f
  swap
  · simp [hf]
  have hh : P.image f ⊆ (shell H x)ᶜ := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_compl.mpr (mt (hf.shell_mem he _).mpr (mem_compl.mp (h.sub hj)))
  have hl := (hf.1.image.part (show P ⊆ shell G x ∪ P from subset_union_right)).linked_part h.conn
  have ht' : P.image f ⊆ B ↔ ¬ P.image f ⊆ A := by
    rw [← ht]
    obtain ⟨i,hi⟩ := h.live
    refine ⟨fun hb h' => (mem_sdiff.mp (hb (mem_image_of_mem _ hi))).2
      (h' (mem_image_of_mem _ hi)),fun hn j hj => mem_sdiff.mpr ⟨hh hj,?_⟩⟩
    intro h'
    exact hn (hl.within ha hh hj h')
  by_cases hk : P.image f ⊆ A <;> simp [hf,ht',hk]

private lemma Frame.switch (h : Frame G H u x A t f g) (hp : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) (ht : (G.neighborSet x).ncard = 3)
    (hs : LitPiece G u x P) :
    let B := (shell G x)ᶜ \ A
    let e := g.trans f.symm
    tally (Beam G x P H f) = rays G x P G A (Equiv.refl _) + rays G x P G B e ∧
    tally (Beam G x P H g) = rays G x P G A e + rays G x P G B (Equiv.refl _) := by
  intro B e
  have ht' := h.moves hp hd
  have hA : A.image f = A.image t := image_congr (fun _ hi => (h.onLeft _ hi).symm)
  have hB : (shell H x)ᶜ \ A.image f = B.image g := by
    rw [hA,show B.image g = B.image t from image_congr (fun _ hi => (h.onRight _ hi).symm)]
    ext i
    obtain ⟨i,rfl⟩ := t.surjective i
    rw [mem_sdiff,image_test,image_test,← ht'.mem]
    exact mem_sdiff.symm
  have hC : Piece H (A.image f) (shell H x)ᶜ := by rw [hA]; exact ht'.move_piece hp
  have hi : Poles G G u x (Equiv.refl V) := ⟨reflexive _ _,rfl,rfl⟩
  have he : Poles G G u x e := h.right.compose h.left.inverse
  have he' (i) (hi : i ∈ shell G x) : g (e i) = f i := by
    rw [← he.reciprocal hd.leaf ht _ hi]
    exact g.apply_symm_apply _
  have he'' (i) (_ : i ∈ shell G x) : f (e i) = g i := f.apply_symm_apply _
  rw [hs.rays_add h.left hC hB,hs.rays_add h.right hC hB,
    rays_move h.mapLeft hi (k := f) (fun _ _ => rfl),rays_move h.mapRight he he',
    rays_move h.mapLeft he he'',rays_move h.mapRight hi (k := g) (fun _ _ => rfl)]
  exact ⟨rfl,rfl⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {t e k l m : V ≃ V} {P Q S T : Finset V}

private def skew (G : SimpleGraph V) (x : V) (A : Finset V) (e : V ≃ V) (P : Finset V) : ℤ :=
  (rays G x P G A (Equiv.refl _) : ℤ) - rays G x P G A e

private lemma cross_terms {a b c d i j m n : ℕ}
    (h : (a + c) * (i + m) + (b + d) * (j + n) =
      (a + d) * (i + n) + (b + c) * (j + m)) :
    ((a : ℤ) - b) * (m - (n : ℤ)) + ((c : ℤ) - d) * (i - (j : ℤ)) = 0 := by
  have ht := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at ht
  linear_combination ht

private lemma Frame.polar (h : Frame G H u x A t f g) (hp : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) (ht : (G.neighborSet x).ncard = 3)
    (hn : ¬ Nonempty (G ≃g H)) (hs : LitPiece G u x P) (hr : LitPiece G u x Q)
    (hw : P.card + Q.card < (shell G x)ᶜ.card) :
    let B := (shell G x)ᶜ \ A
    let e := g.trans f.symm
    skew G x A e P * skew G x B e Q + skew G x B e P * skew G x A e Q = 0 := by
  intro B e
  have h₀ : ApartOn (shell G x) f g := h.differ hp hd hn
  have h₁ : ApartOn (shell G x) (Equiv.refl V) e := by
    obtain ⟨i,hi,hne⟩ := h₀
    refine ⟨i,hi,fun h => hne ?_⟩
    exact (congrArg f h).trans (f.apply_symm_apply _)
  have he : Poles G G u x e := h.right.compose h.left.inverse
  have hi : Poles G G u x (Equiv.refl V) := ⟨reflexive _ _,rfl,rfl⟩
  have eq := hd.beam_pair ht h.left h.right h₀ he h₁ (hs.fan hd.leaf) hs.high hr.high hw
  dsimp only at eq
  have hp' := h.switch hp hd ht hs
  have hq' := h.switch hp hd ht hr
  rw [hs.rays_add hi hp rfl,hr.rays_add hi hp rfl,hs.rays_add he hp rfl,hr.rays_add he hp rfl,
    hp'.1,hp'.2,hq'.1,hq'.2] at eq
  exact cross_terms eq

private lemma skew_zero (hs : A.card < P.card) : skew G x A e P = 0 := by
  have hz (t : V ≃ V) : rays G x P G A t = 0 := by
    apply sum_eq_zero
    intro f _
    refine if_neg fun hf => ?_
    have ht := card_le_card hf.2
    rw [card_image_of_injective _ f.injective] at ht
    exact hs.not_ge ht
  rw [skew,hz,hz,sub_self]

private lemma skew_same (hs : P ⊆ A) (hh : skew G x A e P = 0) :
    ∃ f, Beam G x P G e f ∧ P.image f ⊆ A := by
  have hp : 0 < rays G x P G A (Equiv.refl _) := by
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl _,mem_univ _,?_⟩
    rw [if_pos]
    · decide
    exact ⟨⟨fun _ _ _ _ => Iff.rfl,fun _ _ => rfl⟩,by simpa using hs⟩
  unfold skew at hh
  have ht : 0 < rays G x P G A e := by omega
  exact count_pos ht

private lemma skew_full (h : Aligned G H σ U u x) (hp : Piece G A (shell G x)ᶜ)
    (ht : (G.neighborSet x).ncard = 3) (ha : A.Nonempty)
    (hb : ((shell G x)ᶜ \ A).Nonempty) (hn : ¬ Nonempty (G ≃g H))
    (he : Poles G G u x e) (he' : ApartOn (shell G x) (Equiv.refl _) e) :
    skew G x A e A ≠ 0 := by
  intro hz
  obtain ⟨f,hf,hs⟩ := skew_same (Finset.Subset.refl _) hz
  have hh : A.image f = A := eq_of_subset_of_card_le hs (card_image_of_injective _ f.injective).ge
  refine h.no_flex hp ha hb hn (Flexible.of_switch (t := f) (f := e) ?_ h.leaf ht ?_)
  · refine ⟨he,⟨mem_stable hh,fun _ hi _ hj => hf.1 _ (mem_union_right _ hi)
      _ (mem_union_right _ hj)⟩,?_⟩
    intro i hi j hj
    rw [← hf.2 j hj]
    exact hf.1 _ (mem_union_right _ hi) _ (mem_union_left _ hj)
  obtain ⟨i,hi,hne⟩ := he'
  exact ⟨i,hi,Ne.symm hne⟩

private lemma Frame.silent (h : Frame G H u x A t f g) (hp : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) (ht : (G.neighborSet x).ncard = 3)
    (hn : ¬ Nonempty (G ≃g H)) (hs : LitPiece G u x P) (hw : P ⊂ A)
    (hr : LitPiece G u x ((shell G x)ᶜ \ A)) : skew G x A (g.trans f.symm) P = 0 := by
  let B := (shell G x)ᶜ \ A
  let e := g.trans f.symm
  have he : Poles G G u x e := h.right.compose h.left.inverse
  have h₁ : ApartOn (shell G x) (Equiv.refl V) e := by
    obtain ⟨i,hi,hne⟩ := h.differ hp hd hn
    exact ⟨i,hi,fun h => hne ((congrArg f h).trans (f.apply_symm_apply _))⟩
  have h₂ : (shell G x)ᶜ \ B = A := by
    ext i
    simp only [B,mem_sdiff]
    have hh : i ∈ A → i ∈ (shell G x)ᶜ := fun hi => hp.1 hi
    tauto
  have hnon : ((shell G x)ᶜ \ B).Nonempty := h₂.symm ▸ hs.live.mono hw.1
  have hn' : skew G x B e B ≠ 0 := skew_full hd hp.inverse ht hr.live hnon hn he h₁
  have hc : B.card + A.card = (shell G x)ᶜ.card := card_sdiff_add_card_eq_card hp.1
  have hc' := card_lt_card hw
  have hh : skew G x A e P * skew G x B e B + skew G x B e P * skew G x A e B = 0 :=
    h.polar hp hd ht hn hs hr (show P.card + B.card < _ by omega)
  by_contra hne
  have hz : skew G x B e P = 0 := by
    by_cases hlt : B.card < P.card
    · exact skew_zero hlt
    have ht' : skew G x A e P * skew G x B e P + skew G x B e P * skew G x A e P = 0 :=
      h.polar hp hd ht hn hs hs (by omega)
    rw [mul_comm (skew G x B e P)] at ht'
    have hz : skew G x A e P * skew G x B e P = 0 := by omega
    exact (mul_eq_zero.mp hz).resolve_left hne
  rw [hz,zero_mul,add_zero] at hh
  exact hn' ((mul_eq_zero.mp hh).resolve_left hne)

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private def innerPair (S : Finset V) (a b : V) := (S.erase a).erase b

private lemma inner_iff : i ∈ innerPair S a b ↔ i ∈ S ∧ i ≠ a ∧ i ≠ b := by
  simp only [innerPair,mem_erase]
  tauto

private lemma inner_symm (S : Finset V) (a b : V) : innerPair S a b = innerPair S b a := by
  ext
  simp only [inner_iff,and_comm]

private lemma Linked.shave (hl : Linked G S) (hi : i ∈ S) (hd : (nbr G S i).card ≤ 1)
    (hj : j ∈ S) (hne : i ≠ j) : Linked G (S.erase i) := by
  have h₀ : ({i} : Finset V) ⊆ S := singleton_subset_iff.mpr hi
  obtain ⟨a,ha,b,hb,_,hab⟩ := hl.out h₀ (mem_singleton_self _) hj
    (fun he => hne (mem_singleton.mp he).symm)
  rw [mem_singleton.mp ha] at hab
  have hp : Piece G {i} (S.erase b) := by
    refine ⟨singleton_subset_iff.mpr (mem_erase.mpr ⟨hab.ne,hi⟩),?_⟩
    intro v hv w hw he
    rw [mem_singleton.mp hv] at he
    exact ((mem_erase.mp hw).1 (card_le_one_iff.mp hd
      (mem_filter.mpr ⟨(mem_erase.mp hw).2,he⟩) (mem_filter.mpr ⟨hb,hab⟩))).elim
  simpa only [sdiff_singleton_eq_erase] using hl.remainder hb hp

private lemma Route.inside (p : Route G U P a b) (hz' : z ∈ innerPair P a b) :
    Linked G (innerPair P a b) := by
  obtain ⟨hz,h₁,h₂⟩ := inner_iff.mp hz'
  by_cases he : a = b
  · subst b
    have ht := p.path.1.shave p.safe.1 p.path.tip_degree hz h₁.symm
    simpa [innerPair] using ht
  have ht := p.path.1.shave p.safe.1 p.rev.path.tip_degree hz h₁.symm
  exact ht.shave (mem_erase.mpr ⟨Ne.symm he,p.safe.2.1⟩)
    ((card_le_card (nbr_le _ _ (erase_subset _ _))).trans p.path.tip_degree)
    (mem_erase.mpr ⟨h₁,hz⟩) h₂.symm

private lemma Divide.inside (h : Divide G U L R a b z) (p : Route G U P a b) :
    z ∈ innerPair P a b := inner_iff.mpr
  ⟨h.pass _ p.sub p.path.1 p.safe.1 p.safe.2.1,h.at_left.2.symm,h.rev.at_left.2.symm⟩

private lemma Divide.core_panel (h : Divide G U L R a b z) (p : Route G U P a b)
    (hl : Linked G (innerPair U a b)) : Linked G (innerPair (P ∪ L) a b) := by
  obtain ⟨hz,h₁,h₂⟩ := inner_iff.mp (h.inside p)
  have hs : innerPair U a b ⊆ U := fun _ hi => (inner_iff.mp hi).1
  have hh := h.right.trim hs hl (inner_iff.mpr ⟨h.mid,h₁,h₂⟩)
  have hr : z ∉ R := fun hi => (mem_erase.mp (h.right.1 hi)).1 rfl
  have he : innerPair (P ∪ L) a b = innerPair P a b ∪ (innerPair U a b \ R) := by
    ext i
    simp only [inner_iff,mem_union,mem_sdiff]
    have ht : i ∈ L → i ∈ U := fun hi => (mem_erase.mp (h.left.1 hi)).2
    have ht' : i ∈ L → i ∉ R := fun hi => disjoint_left.mp h.sep hi
    have hi : i = z → i ∈ P := fun he => he.symm ▸ hz
    have hv := h.all i
    tauto
  rw [he]
  exact (p.inside (h.inside p)).join_at hh (h.inside p)
    (mem_sdiff.mpr ⟨inner_iff.mpr ⟨h.mid,h₁,h₂⟩,hr⟩)

private lemma Route.first_step (p : Route G U P a b) (hz : z ∈ innerPair P a b) (hn : ¬ G.Adj a b) :
    ∃ i ∈ innerPair P a b, G.Adj a i := by
  obtain ⟨hz,h₁,_⟩ := inner_iff.mp hz
  obtain ⟨i,hi,j,hj,_,he⟩ := p.path.1.out (singleton_subset_iff.mpr p.safe.1)
    (mem_singleton_self _) hz (fun hh => h₁ (mem_singleton.mp hh))
  rw [mem_singleton.mp hi] at he
  exact ⟨_,inner_iff.mpr ⟨hj,he.ne',fun h => hn (h ▸ he)⟩,he⟩

private lemma Divide.no_direct (h : Divide G U L R a b z) : ¬ G.Adj a b :=
  h.no_edge h.start h.finish

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private def ReachesBoth (G : SimpleGraph V) (P : Finset V) (a b : V) :=
  Linked G P ∧ Door G P a ∧ Door G P b

private lemma Fork_contact (hn : ¬ HasK4Minor G) (ha : a ∉ U) (hb : b ∉ U) (hx : x ∉ U)
    (hne : a ≠ b) (he : G.Adj x a) (he' : G.Adj x b)
    (hP : P ⊆ U) (hQ : Q ⊆ U) (hp : ReachesBoth G P a b)
    (hq : ReachesBoth G Q a b) (hd : Disjoint P Q) (hc : Contact G P Q) : False := by
  have h₁ : Disjoint ({a,x} : Finset V) U :=
    disjoint_insert_left.mpr ⟨ha,disjoint_singleton_left.mpr hx⟩
  have h₂ : Disjoint ({b} : Finset V) U := disjoint_singleton_left.mpr hb
  have h₃ : Disjoint ({a,x} : Finset V) {b} := disjoint_singleton_right.mpr
    (by simp [Ne.symm hne,he'.ne'])
  obtain ⟨i,hi,hia⟩ := hp.2.1
  obtain ⟨j,hj,hja⟩ := hq.2.1
  obtain ⟨k,hk,hkb⟩ := hp.2.2
  obtain ⟨l,hl,hlb⟩ := hq.2.2
  exact hn (four_parts hp.1 hq.1 (linked_one G b) hd (h₂.mono_right hP).symm
    (h₂.mono_right hQ).symm (h₁.mono_right hP) (h₁.mono_right hQ) h₃ hc
    ⟨_,hk,_,mem_singleton_self _,hkb⟩ ⟨_,hl,_,mem_singleton_self _,hlb⟩
    hi hj (mem_singleton_self _) (linked_pair he.symm)
    ⟨_,mem_insert_self _ _,hia.symm⟩ ⟨_,mem_insert_self _ _,hja.symm⟩
    ⟨_,mem_insert_of_mem (mem_singleton_self _),he'⟩)

private lemma Fork_barrier (hn : ¬ HasK4Minor G) (ha : a ∉ U) (hb : b ∉ U) (hx : x ∉ U)
    (hne : a ≠ b) (he : G.Adj x a) (he' : G.Adj x b)
    (hu : ReachesBoth G U a b) :
    ∃ z ∈ U, ∀ T ⊆ U, ReachesBoth G T a b → z ∈ T := by
  by_contra! h
  obtain ⟨i,hi,hia⟩ := hu.2.1
  obtain ⟨T,hT,hT',hi'⟩ := h i hi
  let W := U.powerset.filter fun S => Linked G S ∧ i ∈ S ∧
    ∃ B ⊆ U, ReachesBoth G B a b ∧ Disjoint S B
  have hw : ({i} : Finset V) ∈ W := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),linked_one _ _,mem_singleton_self _,
      T,hT,hT',disjoint_singleton_left.mpr hi'⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image W Finset.card ⟨_,hw⟩
  obtain ⟨hs,hl,hiS,B,hB,hB',hdis⟩ := mem_filter.mp hs
  have hs := mem_powerset.mp hs
  have maximal (v) (hv : v ∈ S) (w) (hw : w ∈ U) (hw' : w ∉ S) (hvw : G.Adj v w)
      (D) (hD : D ⊆ U) (hD' : ReachesBoth G D a b) (hd : Disjoint S D) : w ∈ D := by
    by_contra hh
    have h₁ : insert w S ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hs),
      hl.insert_vertex hv hvw,mem_insert_of_mem hiS,D,hD,hD',disjoint_insert_left.mpr ⟨hh,hd⟩⟩
    have h₂ := hmax _ h₁
    rw [card_insert_of_notMem hw'] at h₂
    omega
  obtain ⟨p,hp,hpa⟩ := hB'.2.1
  obtain ⟨q,hq,hqb⟩ := hB'.2.2
  obtain ⟨Q,hQ,hq'⟩ := linked_minimal hB'.1 hp hq
  have hQ' : ReachesBoth G Q a b := ⟨hq'.1,⟨p,hq'.2.1,hpa⟩,q,hq'.2.2.1,hqb⟩
  have h₀ := hQ.trans hB
  have hd := hdis.mono_right hQ
  obtain ⟨s,hs',z,hz,hz',hsz⟩ := hu.1.out hs hiS (hB hp) (disjoint_right.mp hdis hp)
  have hzQ := maximal s hs' z hz hz' hsz Q h₀ hQ' hd
  have hbs : ¬ Door G S b := fun hh => Fork_contact hn ha hb hx hne he he' hs h₀
    ⟨hl,⟨i,hiS,hia⟩,hh⟩ hQ' hd ⟨s,hs',z,hzQ,hsz⟩
  have unique (v) (hv : v ∈ S) (w) (hw : w ∈ U) (hw' : w ∉ S) (hvw : G.Adj v w) :
      w = z := by
    by_contra hwz
    have hwQ := maximal _ hv _ hw hw' hvw Q h₀ hQ' hd
    let L : Finset V := insert b {a,x}
    have hlL : Linked G L := (linked_pair he.symm).insert_vertex
      (mem_insert_of_mem (mem_singleton_self _)) he'
    have htL : Disjoint L U := disjoint_insert_left.mpr
      ⟨hb,disjoint_insert_left.mpr ⟨ha,disjoint_singleton_left.mpr hx⟩⟩
    have hxa : Door G L p := ⟨a,by simp [L],hpa.symm⟩
    have hxb : Door G L q := ⟨b,mem_insert_self _ _,hqb.symm⟩
    have hxi : Door G L i := ⟨a,by simp [L],hia.symm⟩
    apply hn
    rcases hq'.split hwQ hzQ hwz with ht|ht
    · exact ht.four hl hd (htL.mono_right h₀) (htL.mono_right hs)
        ⟨v,hv,hvw⟩ ⟨s,hs',hsz⟩ hiS hlL hxa hxb hxi
    exact ht.four hl hd (htL.mono_right h₀) (htL.mono_right hs)
      ⟨s,hs',hsz⟩ ⟨v,hv,hvw⟩ hiS hlL hxa hxb hxi
  obtain ⟨D,hD,hD',hzD⟩ := h _ hz
  have hd' : Disjoint S D := by
    by_contra hh
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hh
    obtain ⟨w,hw,hwb⟩ := hD'.2.2
    have hw' := hD'.1 (· ∈ S) _ hv' hv (by
      intro c _ d hd hcd hc
      by_contra hh
      exact hzD (unique _ hc _ (hD hd) hh hcd ▸ hd)) w hw
    exact hbs ⟨w,hw',hwb⟩
  exact hzD (maximal _ hs' _ hz hz' hsz D hD hD' hd')

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private structure PairRoot (G : SimpleGraph V) (u x a b : V) : Prop where
  leaf : LeafAt G u x
  ne : a ≠ b
  pins_eq : pins G u x = {a,b}

private lemma PairRoot.rev (h : PairRoot G u x a b) : PairRoot G u x b a :=
  ⟨h.leaf,h.ne.symm,h.pins_eq.trans (pair_comm _ _)⟩

private lemma PairRoot.left (h : PairRoot G u x a b) : a ∈ pins G u x := by
  rw [h.pins_eq]
  exact mem_insert_self _ _

private lemma PairRoot.edge (h : PairRoot G u x a b) : G.Adj x a := (pins_mem.mp h.left).2

private lemma PairRoot.in_shell (h : PairRoot G u x a b) : a ∈ shell G x :=
  shell_mem.mpr (.inr h.edge)

private lemma PairRoot.degree (h : PairRoot G u x a b) : (G.neighborSet x).ncard = 3 := by
  have h₁ : u ∈ nbr G univ x := mem_filter.mpr ⟨mem_univ _,h.leaf.edge.symm⟩
  have h₂ : (pins G u x).card = 2 := by rw [h.pins_eq,card_pair h.ne]
  have h₃ := card_erase_add_one h₁
  rw [nbr_all] at h₃
  unfold pins at h₂
  omega

private lemma PairRoot.shell_cases (h : PairRoot G u x a b) (hi : i ∈ shell G x) :
    i = x ∨ i = u ∨ i = a ∨ i = b := by
  rcases shell_mem.mp hi with he|he
  · exact .inl he
  by_cases hu : i = u
  · exact .inr (.inl hu)
  have h₁ : i ∈ pins G u x := pins_mem.mpr ⟨hu,he⟩
  rw [h.pins_eq,mem_insert,mem_singleton] at h₁
  exact .inr (.inr h₁)

private lemma PairRoot.flip (h : PairRoot G u x a b) (he : Poles G G u x e)
    (hn : ApartOn (shell G x) (Equiv.refl _) e) : e a = b := by
  have h₁ := he.pin h.left
  rw [h.pins_eq,mem_insert,mem_singleton] at h₁
  refine h₁.resolve_left fun ha => ?_
  have hid : Poles G G u x (Equiv.refl V) := ⟨reflexive _ _,rfl,rfl⟩
  obtain ⟨i,hi,hne⟩ := hn
  exact hne (hid.one_pin he h.leaf h.degree h.left ha.symm _ hi)

private lemma PairRoot.full (h : PairRoot G u x a b) (hp : Piece G A (shell G x)ᶜ)
    (ha : ReachesBoth G A a b) (ht : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard) :
    LitPiece G u x A := by
  obtain ⟨hl,⟨s,hs,hsa⟩,t,ht',htb⟩ := ha
  have hx := mem_union_left A (shell_center G x)
  have huv := mem_union_left A h.leaf.shell
  have h₁ (i) (hi : i ∈ A) : i ≠ x := fun e =>
    mem_compl.mp (hp.1 hi) (e.symm ▸ shell_center G x)
  refine ⟨hp.1,⟨_,hs⟩,hl,huv,?_⟩
  intro i hi hin
  rcases mem_union.mp hi with hi|hi
  · rcases h.shell_cases hi with rfl|rfl|rfl|rfl
    · exact at_least_two (mem_union_left _ h.in_shell) (mem_union_left _ h.rev.in_shell)
        h.ne h.edge h.rev.edge
    · contradiction
    · exact at_least_two (mem_union_right _ hs) hx (h₁ _ hs) hsa.symm h.edge.symm
    exact at_least_two (mem_union_right _ ht') hx (h₁ _ ht') htb.symm h.rev.edge.symm
  have hle : nbr G univ i ⊆ nbr G (shell G x ∪ A) i :=
    fun j hj => mem_filter.mpr ⟨hp.adj_shell hi (mem_filter.mp hj).2,(mem_filter.mp hj).2⟩
  exact (ht _ hin).trans ((nbr_all _ _).ge.trans (card_le_card hle))

private lemma PairRoot.free (h : PairRoot G u x a b) (hp : A ⊆ (shell G x)ᶜ)
    (he : Poles G G u x e) (hn : ApartOn (shell G x) (Equiv.refl _) e)
    (hf : Moves G A G A f)
    (ha : ∀ i ∈ A, G.Adj i a ↔ G.Adj (f i) b)
    (hb : ∀ i ∈ A, G.Adj i b ↔ G.Adj (f i) a) : Flexible G A u x := by
  have aux (i) (hi : i ∈ A) : ¬ G.Adj i x ∧ ¬ G.Adj i u :=
    ⟨fun he => mem_compl.mp (hp hi) (shell_mem.mpr (.inr he.symm)),fun he =>
      mem_compl.mp (hp hi) (shell_mem.mpr (.inl ((h.leaf _).mp he.symm)))⟩
  refine Flexible.of_switch (f := e) (t := f) ⟨he,hf,?_⟩ h.leaf h.degree ?_
  · intro i hi j hj
    rcases h.shell_cases hj with rfl|rfl|rfl|rfl
    · rw [he.2.2]
      exact iff_of_false (aux _ hi).1 (aux _ ((hf.mem _).mp hi)).1
    · rw [he.2.1]
      exact iff_of_false (aux _ hi).2 (aux _ ((hf.mem _).mp hi)).2
    · rw [h.flip he hn]
      exact ha _ hi
    rw [h.rev.flip he hn]
    exact hb _ hi
  obtain ⟨i,hi,hne⟩ := hn
  exact ⟨_,hi,Ne.symm hne⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private def SameInside (G K : SimpleGraph V) (a b : V) :=
  ∀ i, i ≠ a → i ≠ b → ∀ j, G.Adj i j ↔ K.Adj i j

omit [Fintype V] in
private lemma SameInside.rev (h : SameInside G K a b) : SameInside G K b a :=
  fun _ hb ha => h _ ha hb

omit [Fintype V] in
private lemma SameInside.switch (h : SameInside G K a b) (hs : CopyPart G S G f)
    (ha : f a = b) (hb : f b = a) : CopyPart K S K f := by
  have step (i) (hi : i ∈ S) (hi' : i ≠ a) (hi'' : i ≠ b) (j) (hj : j ∈ S) :
      K.Adj i j ↔ K.Adj (f i) (f j) := by
    rw [← h _ hi' hi'',hs _ hi _ hj,h _ (by rw [← hb]; exact f.injective.ne hi'')
      (by rw [← ha]; exact f.injective.ne hi')]
  intro i hi j hj
  by_cases he : i = a ∨ i = b
  swap
  · exact step _ hi (not_or.mp he).1 (not_or.mp he).2 _ hj
  by_cases he' : j = a ∨ j = b
  swap
  · rw [K.adj_comm,K.adj_comm (f i)]
    exact step _ hj (not_or.mp he').1 (not_or.mp he').2 _ hi
  rcases he with rfl|rfl <;> rcases he' with rfl|rfl <;> simp [ha,hb,K.adj_comm]

omit [Fintype V] in
private lemma SameInside.link (h : SameInside G K a b) (hl : Linked K (innerPair S a b)) :
    Linked G (innerPair S a b) :=
  fun p i hi hpi hs => hl p i hi hpi (fun j hj k hk he =>
    hs j hj k hk ((h _ (inner_iff.mp hj).2.1 (inner_iff.mp hj).2.2 _).mpr he))

private lemma PairRoot.fit (h : PairRoot G u x a b) (hs : SafePair K S a b)
    (hc : SameInside G K a b) (hl : Linked K (innerPair S a b))
    (hi : innerPair S a b ⊆ (shell G x)ᶜ)
    (ha : Door K (innerPair S a b) a) (hb : Door K (innerPair S a b) b) :
    LitPiece G u x (innerPair S a b) := by
  let R := shell G x ∪ innerPair S a b
  have hR : S ⊆ R := by
    intro i h'
    by_cases he : i = a
    · exact mem_union_left _ (he.symm ▸ h.in_shell)
    by_cases he' : i = b
    · exact mem_union_left _ (he'.symm ▸ h.rev.in_shell)
    exact mem_union_right _ (inner_iff.mpr ⟨h',he,he'⟩)
  have step (i) (hi' : i ∈ innerPair S a b) (j) (he : K.Adj i j) :=
    (hc _ (inner_iff.mp hi').2.1 (inner_iff.mp hi').2.2 _).mpr he
  have h₁ (i) (hi' : i ∈ innerPair S a b) : i ≠ x := fun he =>
    mem_compl.mp (hi hi') (he.symm ▸ shell_center G x)
  obtain ⟨i,hi',hia⟩ := ha
  obtain ⟨j,hj,hjb⟩ := hb
  refine ⟨hi,⟨_,hi'⟩,hc.link hl,mem_union_left _ h.leaf.shell,?_⟩
  intro v hv hvu
  rcases mem_union.mp hv with hv|hv
  · have hx := mem_union_left (innerPair S a b) (shell_center G x)
    rcases h.shell_cases hv with he|he|he|he
    · rw [he]
      exact at_least_two (hR hs.1) (hR hs.2.1) h.ne h.edge h.rev.edge
    · contradiction
    · rw [he]
      exact at_least_two (mem_union_right _ hi') hx (h₁ _ hi') (step _ hi' _ hia).symm h.edge.symm
    rw [he]
    exact at_least_two (mem_union_right _ hj) hx (h₁ _ hj) (step _ hj _ hjb).symm h.rev.edge.symm
  obtain ⟨hv',hne,hne'⟩ := inner_iff.mp hv
  refine (hs.2.2 v hv' hne hne').trans (card_le_card ?_)
  intro w hw
  exact mem_filter.mpr ⟨hR (mem_filter.mp hw).1,step _ hv _ (mem_filter.mp hw).2⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private def noChord (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ (i ≠ a ∧ i ≠ b ∨ j ≠ a ∧ j ≠ b)
  symm := ⟨fun _ _ h => ⟨h.1.symm,or_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
private lemma noChord.inside (G : SimpleGraph V) (a b : V) : SameInside G (noChord G a b) a b :=
  fun _ ha hb _ => ⟨fun he => ⟨he,.inl ⟨ha,hb⟩⟩,fun he => he.1⟩

omit [Fintype V] in
private lemma noChord.missing (G : SimpleGraph V) (a b : V) : ¬ (noChord G a b).Adj a b :=
  fun h => h.2.elim (fun he => he.1 rfl) (fun he => he.2 rfl)

omit [Fintype V] in
private lemma SameInside.symm (h : SameInside G K a b) : SameInside K G a b :=
  fun _ ha hb _ => (h _ ha hb _).symm

omit [Fintype V] in
private lemma same_door (h : SameInside G K a b) (ha : Door G (innerPair S a b) c) :
    Door K (innerPair S a b) c := by
  obtain ⟨i,hi,he⟩ := ha
  exact ⟨i,hi,(h _ (inner_iff.mp hi).2.1 (inner_iff.mp hi).2.2 _).mp he⟩

omit [Fintype V] in
private lemma Route.bridge (p : Route K T P a b) (hn : ¬ K.Adj a b) (hab : a ≠ b) :
    ReachesBoth K (innerPair P a b) a b := by
  obtain ⟨i,hi,j,hj,hj',he⟩ := p.path.1.out (singleton_subset_iff.mpr p.safe.1)
    (mem_singleton_self _) p.safe.2.1 (fun hh => hab (mem_singleton.mp hh).symm)
  rw [mem_singleton.mp hi] at he
  have hjb : j ≠ b := fun hh => hn (hh ▸ he)
  have hm := inner_iff.mpr ⟨hj,he.ne',hjb⟩
  have hm' : j ∈ innerPair P b a := by rwa [inner_symm]
  obtain ⟨k,hk,hkb⟩ := p.rev.first_step hm' (mt SimpleGraph.Adj.symm hn)
  rw [inner_symm] at hk
  exact ⟨p.inside hm,⟨j,hm,he.symm⟩,k,hk,hkb.symm⟩

omit [Fintype V] in
private lemma SameInside.bridge (h : SameInside G K a b)
    (ha : ReachesBoth G (innerPair S a b) a b) : ReachesBoth K (innerPair S a b) a b :=
  ⟨h.symm.link ha.1,same_door h ha.2.1,same_door h ha.2.2⟩

omit [Fintype V] in
private lemma SameInside.separate (h : SameInside G K a b) (hn : ¬ K.Adj a b) (hab : a ≠ b)
    (hz : ∀ Q ⊆ innerPair T a b, ReachesBoth G Q a b → z ∈ Q) :
    Between K T z a b := by
  intro S hs hl ha hb
  obtain ⟨P,p⟩ := choose_route hl ha hb
  have h₁ : innerPair P a b ⊆ innerPair T a b := fun _ hi =>
    inner_iff.mpr ⟨hs (p.sub (inner_iff.mp hi).1),(inner_iff.mp hi).2⟩
  exact p.sub (inner_iff.mp (hz _ h₁ (h.symm.bridge (p.bridge hn hab)))).1

omit [Fintype V] in
private lemma Divide.left_link (h : Divide K T L R a b z)
    (ht : ∀ S, Piece K S (T.erase z) → S.Nonempty → a ∈ S ∨ b ∈ S) :
    Linked K L := by
  obtain ⟨A,ha,hl,hp⟩ := component_at K (h.left.1 h.start)
  have h₁ := hl.within h.left hp.1 ha h.start
  have he : L = A := by
    refine Finset.Subset.antisymm ?_ h₁
    intro i hi
    obtain ⟨B,hb,hb',hq⟩ := component_at K (h.left.1 hi)
    have h₂ := hb'.within h.left hq.1 hb hi
    have h₃ := (ht B hq ⟨_,hb⟩).resolve_right (fun h' => h.not_left (h₂ h'))
    exact hb'.within hp hq.1 h₃ ha hb
  rw [he]
  exact hl

omit [Fintype V] in
private lemma inner_insert (ha : a ∉ A) (hb : b ∉ A) :
    innerPair (insert a (insert b A)) a b = A := by
  ext i
  simp only [inner_iff,mem_insert]
  have h₁ : i ∈ A → i ≠ a := fun hi h => ha (h ▸ hi)
  have h₂ : i ∈ A → i ≠ b := fun hi h => hb (h ▸ hi)
  tauto

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private lemma PairRoot.divisor (r : PairRoot G u x a b)
    (hp : Piece G A (shell G x)ᶜ) (hA : A = innerPair T a b)
    (ha : a ∈ T) (hb : b ∈ T) (hk : SameInside G K a b)
    (hco : ReachesBoth G A a b) (hm : ¬ HasK4Minor G)
    (hn : ¬ K.Adj a b) :
    ∃ z ∈ A, ∃ L R, Divide K T L R a b z := by
  have hh (i) (hi : i ∈ shell G x) : i ∉ A := fun h => mem_compl.mp (hp.1 h) hi
  obtain ⟨z,hz,hz'⟩ := Fork_barrier hm (hh _ r.in_shell) (hh _ r.rev.in_shell)
    (hh _ (shell_center _ _)) r.ne r.edge r.rev.edge hco
  have hz₀ := inner_iff.mp (hA ▸ hz : z ∈ innerPair T a b)
  rw [hA] at hz'
  exact ⟨z,hz,(hk.separate hn r.ne hz').split hz₀.1 ha hb hz₀.2.1.symm hz₀.2.2.symm⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private lemma PairRoot.either_degree (r : PairRoot G u x a b)
    (h : Aligned G H σ U u x) (hf : Poles G H u x f) :
    (G.neighborSet a).ncard = (H.neighborSet (f a)).ncard ∨
    (G.neighborSet b).ncard = (H.neighborSet (f a)).ncard := by
  have ha := pins_mem.mp (hf.pin r.left)
  have hv := h.two ((h.part _).mpr ⟨ha.1,ha.2.ne'⟩)
  let d := (H.neighborSet (f a)).ncard - 1
  have hd : (H.neighborSet (f a)).ncard = d + 1 := by unfold d; omega
  have ht : 0 < ringCount G x d := by
    rw [h.deck.ringCount,h.at_x]
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha.2⟩,hd⟩⟩
  obtain ⟨i,hi⟩ := card_pos.mp ht
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have hk : (G.neighborSet i).ncard = (H.neighborSet (f a)).ncard := he.trans hd.symm
  have hne : i ≠ u := by
    intro e
    rw [e,r.leaf.deg] at hk
    omega
  have hh : i ∈ pins G u x := pins_mem.mpr ⟨hne,(mem_filter.mp hi).2⟩
  rw [r.pins_eq,mem_insert,mem_singleton] at hh
  rcases hh with hi|hi
  · exact .inl (hi ▸ hk)
  exact .inr (hi ▸ hk)

private lemma PairRoot.side_degree (r : PairRoot G u x a b) :
    (nbr G (shell G x) a).card = (nbr G (shell G x) b).card := by
  have hm (i : V) : i ∈ shell G x ↔ Equiv.swap a b i ∈ shell G x := by
    by_cases hi : i = a
    · rw [hi,Equiv.swap_apply_left]
      exact iff_of_true r.in_shell r.rev.in_shell
    by_cases hi' : i = b
    · rw [hi',Equiv.swap_apply_right]
      exact iff_of_true r.rev.in_shell r.in_shell
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  apply card_equiv (Equiv.swap a b)
  intro i
  rw [nbr,nbr,mem_filter,mem_filter,← hm]
  apply and_congr_right
  intro hi
  rcases r.shell_cases hi with e|e|e|e
  · rw [e,Equiv.swap_apply_of_ne_of_ne r.edge.ne r.rev.edge.ne]
    exact iff_of_true r.edge.symm r.rev.edge.symm
  · rw [e,Equiv.swap_apply_of_ne_of_ne (Ne.symm (pins_mem.mp r.left).1)
        (Ne.symm (pins_mem.mp r.rev.left).1)]
    exact iff_of_false (fun h => r.edge.ne' ((r.leaf _).mp h.symm))
      (fun h => r.rev.edge.ne' ((r.leaf _).mp h.symm))
  · simp [e]
  rw [e,Equiv.swap_apply_right,G.adj_comm]

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

omit [Fintype V] in
private lemma PairCover.simple (h : PairCover G C) (hs : Piece G A C)
    (ha : A.Nonempty) (hb : (C \ A).Nonempty) : Linked G A := by
  obtain ⟨L,R,hu,hL,hR⟩ := h
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have hi' : i ∈ L ∪ R := hu.symm ▸ hs.1 hi
  have h₁ {P Q : Finset V} (he : P ∪ Q = C) (hp : Linked G P) (hq : Linked G Q)
      (hi₁ : i ∈ P) : Linked G A := by
    have H₁ := hp.within hs (show P ⊆ C by rw [← he]; exact subset_union_left) hi₁ hi
    have H₂ : j ∈ Q := (mem_union.mp (he.symm ▸ hj : j ∈ P ∪ Q)).resolve_left (mt (@H₁ _) hj')
    have H₃ := hq.within hs.inverse (show Q ⊆ C by rw [← he]; exact subset_union_right)
      H₂ (mem_sdiff.mpr ⟨hj,hj'⟩)
    have ht : A = P := Finset.Subset.antisymm (fun k hk => (mem_union.mp
      (he.symm ▸ hs.1 hk : k ∈ P ∪ Q)).resolve_right fun h' => (mem_sdiff.mp (H₃ h')).2 hk) H₁
    rwa [ht]
  rcases mem_union.mp hi' with hi'|hi'
  · exact h₁ hu hL hR hi'
  exact h₁ ((union_comm _ _).trans hu) hR hL hi'

private lemma PairRoot.door (r : PairRoot G u x a b) (hp : Piece G A (shell G x)ᶜ)
    (ha : A.Nonempty) (hc : Linked G ((univ.erase u).erase b)) : Door G A a := by
  have hx : x ∉ A := fun h => mem_compl.mp (hp.1 h) (shell_center _ _)
  have hs : A ⊆ (univ.erase u).erase b := fun i hi =>
    mem_erase.mpr ⟨fun h => mem_compl.mp (hp.1 hi) (h.symm ▸ r.rev.in_shell),mem_erase.mpr
      ⟨fun h => mem_compl.mp (hp.1 hi) (h.symm ▸ r.leaf.shell),mem_univ _⟩⟩
  obtain ⟨i,hi⟩ := ha
  obtain ⟨i,hi,j,hj,hj',he⟩ := hc.out hs hi
    (mem_erase.mpr ⟨r.rev.edge.ne,mem_erase.mpr ⟨r.leaf.ne.symm,mem_univ _⟩⟩) hx
  rcases r.shell_cases ((mem_union.mp (hp.adj_shell hi he)).resolve_right hj') with e|e|e|e
  · exact (mem_compl.mp (hp.1 hi) (shell_mem.mpr (.inr (e ▸ he.symm)))).elim
  · exact ((mem_erase.mp (mem_erase.mp hj).2).1 e).elim
  · exact ⟨_,hi,e ▸ he⟩
  exact ((mem_erase.mp hj).1 e).elim

private lemma PairRoot.each (r : PairRoot G u x a b) (hp : Piece G A (shell G x)ᶜ)
    (ha : A.Nonempty) (hb : ((shell G x)ᶜ \ A).Nonempty)
    (ht : PairCover G (shell G x)ᶜ)
    (hc : ∀ v ≠ u, Linked G ((univ.erase u).erase v)) :
    ReachesBoth G A a b :=
  ⟨ht.simple hp ha hb,r.door hp ha (hc _ (pins_mem.mp r.rev.left).1),
    r.rev.door hp ha (hc _ (pins_mem.mp r.left).1)⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

/-- The portion of a probe outside its specified endpoint. -/
private structure Lobe (G : SimpleGraph V) (S : Finset V) (a : V) : Prop where
  conn : Linked G S
  hits : Door G S a
  high : ∀ i ∈ S, 2 ≤ (nbr G (insert a S) i).card

private structure Prong (G : SimpleGraph V) (u x a : V) (P : Finset V) : Prop extends Lobe G P a where
  pin : a ∈ pins G u x
  sub : P ⊆ (shell G x)ᶜ

private def finger (u x a : V) (P : Finset V) := insert u (insert x (insert a P))

private def spot (G : SimpleGraph V) (u x a : V) (P : Finset V) (H : SimpleGraph V) (d : V) :=
  fun f : V ≃ V => pointed (CopyPart G (finger u x a P) H) u u f ∧ f a = d

private lemma Prong.sound (h : Prong G u x a P) (hu : LeafAt G u x) :
    Sound G (finger u x a P) u := by
  obtain ⟨ha,he⟩ := pins_mem.mp h.pin
  have hx : x ∈ finger u x a P := mem_insert_of_mem (mem_insert_self _ _)
  have hs : insert a P ⊆ finger u x a P := (subset_insert _ _).trans (subset_insert _ _)
  have hu' : u ∈ finger u x a P := mem_insert_self _ _
  refine ⟨hu',?_⟩
  intro i hi hne
  rcases mem_insert.mp ((mem_insert.mp hi).resolve_left hne) with e|hi
  · rw [e]
    exact at_least_two (hs (mem_insert_self _ _)) hu' ha he hu.edge.symm
  rcases mem_insert.mp hi with e|hi
  · rw [e]
    obtain ⟨j,hj,hja⟩ := h.hits
    exact at_least_two (hs (mem_insert_of_mem hj)) hx
      (fun e => mem_compl.mp (h.sub hj) (e.symm ▸ shell_center G x)) hja.symm he.symm
  exact (h.high _ hi).trans (card_le_card (nbr_le _ _ hs))

private lemma Prong.anchor (h : Prong G u x a P) (hu : LeafAt G u x) (hv : LeafAt H u x)
    (hf : pointed (CopyPart G (finger u x a P) H) u u f) :
    f x = x ∧ f a ∈ pins H u x ∧ P.image f ⊆ (shell H x)ᶜ := by
  have hu' : u ∈ finger u x a P := mem_insert_self _ _
  have hx : x ∈ finger u x a P := mem_insert_of_mem (mem_insert_self _ _)
  have hs : insert a P ⊆ finger u x a P := (subset_insert _ _).trans (subset_insert _ _)
  have hfx : f x = x := (hv _).mp (hf.2 ▸ (hf.1 _ hu' _ hx).mp hu.edge)
  obtain ⟨ha,he⟩ := pins_mem.mp h.pin
  have hfa := (hf.1 _ hx _ (hs (mem_insert_self _ _))).mp he
  rw [hfx] at hfa
  refine ⟨hfx,pins_mem.mpr ⟨by rw [← hf.2]; exact f.injective.ne ha,hfa⟩,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  refine mem_compl.mpr (fun hj' => mem_compl.mp (h.sub hj) ?_)
  rw [shell_mem,← hfx] at hj'
  exact shell_mem.mpr (hj'.imp (fun h => f.injective h) (hf.1 _ hx _ (hs (mem_insert_of_mem hj))).mpr)

private lemma Prong.on_pin (h : Prong G u x a P) (hu : LeafAt G u x) (hv : LeafAt H u x)
    (hr : PairRoot H u x c d)
    (hf : pointed (CopyPart G (finger u x a P) H) u u f) : f a = c ∨ f a = d := by
  have hh := (h.anchor hu hv hf).2.1
  rwa [hr.pins_eq,mem_insert,mem_singleton] at hh

private lemma Prong.missing (h : Prong G u x a P) (hu : LeafAt G u x)
    (k : Prong G u x b Q) (hv : LeafAt H u x) (hr : PairRoot H u x c d)
    (hf : Duo G (finger u x a P) (finger u x b Q) u H u e f) (he : e b = a) :
    finger u x a P ∪ (finger u x b Q).image e ≠ univ := by
  obtain ⟨i,hi,hne⟩ : ∃ i ∈ pins H u x, i ≠ f a := by
    by_cases eq : c = f a
    · exact ⟨_,hr.rev.left,eq ▸ Ne.symm hr.ne⟩
    exact ⟨_,hr.left,eq⟩
  have miss {k : V} {S : Finset V} {g : V ≃ V} (t : Prong G u x k S)
      (hg : pointed (CopyPart G (finger u x k S) H) u u g) (hk : g k = f a)
      (j) (hj : j ∈ finger u x k S) : g j ≠ i := by
    obtain ⟨hx,_,hs⟩ := t.anchor hu hv hg
    obtain ⟨hi',hxi⟩ := pins_mem.mp hi
    rcases mem_insert.mp hj with rfl|hj
    · rw [hg.2]; exact Ne.symm hi'
    rcases mem_insert.mp hj with rfl|hj
    · rw [hx]; exact hxi.ne
    rcases mem_insert.mp hj with rfl|hj
    · rw [hk]; exact Ne.symm hne
    exact fun h => mem_compl.mp (hs (mem_image_of_mem _ hj)) (shell_mem.mpr (.inr (h.symm ▸ hxi)))
  intro heq
  have ht : f.symm i ∈ finger u x a P ∪ (finger u x b Q).image e :=
    heq.symm ▸ mem_univ (f.symm i)
  rcases mem_union.mp ht with hh|hh
  · exact miss h hf.1 rfl _ hh (f.apply_symm_apply _)
  obtain ⟨j,hj,he'⟩ := mem_image.mp hh
  exact miss k hf.2 (congrArg f he) j hj ((congrArg f he').trans (f.apply_symm_apply i))

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private lemma spot_join (h : Prong G u x a P) (hu : LeafAt G u x) (hr : PairRoot H u x c d)
    (b : V) (Q : Finset V) (e : V ≃ V) :
    tally (fun f => spot G u x a P H c f ∧ spot G u x b Q H c (e.trans f)) +
    tally (fun f => spot G u x a P H d f ∧ spot G u x b Q H d (e.trans f)) =
    if e b = a then tally (Duo G (finger u x a P) (finger u x b Q) u H u e) else 0 := by
  split
  swap
  · rename_i he
    have h₀ (v : V) : tally (fun f => spot G u x a P H v f ∧
        spot G u x b Q H v (e.trans f)) = 0 := by
      apply sum_eq_zero
      intro f _
      exact if_neg (fun h => he (f.injective (h.2.2.trans h.1.2.symm)))
    rw [h₀,h₀,add_zero]
  rename_i he
  unfold tally
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hp : Duo G (finger u x a P) (finger u x b Q) u H u e f
  · rcases h.on_pin hu hr.leaf hr hp.1 with hc|hd
    · simp [spot,Equiv.trans_apply,he,hc,hr.ne,hp,hp.1,hp.2]
    simp [spot,Equiv.trans_apply,he,hd,hr.ne.symm,hp,hp.1,hp.2]
  have ht (v : V) : ¬ (spot G u x a P H v f ∧ spot G u x b Q H v (e.trans f)) :=
    fun h => hp ⟨h.1.1,h.2.1⟩
  rw [if_neg (ht _),if_neg (ht _),if_neg hp,add_zero]

private lemma PairRoot.carry (r : PairRoot G u x a b) (hf : Poles G H u x f)
    (hh : LeafAt H u x) : PairRoot H u x (f a) (f b) := by
  refine ⟨hh,f.injective.ne r.ne,?_⟩
  ext i
  obtain ⟨j,rfl⟩ := f.surjective i
  have h₁ : f j ∈ pins H u x ↔ j ∈ pins G u x :=
    ⟨fun h => by simpa using hf.inverse.pin h,hf.pin⟩
  simp only [h₁,r.pins_eq,mem_insert,mem_singleton,f.injective.eq_iff]

private lemma Aligned.spot_pair (hd : Aligned G H σ U u x) (r : PairRoot G u x a b)
    (hf : Poles G H u x f)
    (hp : Prong G u x c P) (hq : Prong G u x d Q) :
    let J := fun K i => tally (spot G u x c P K i) * tally (spot G u x d Q K i)
    J G a + J G b = J H (f a) + J H (f b) := by
  intro J
  unfold J
  rw [← convolution,← convolution,← convolution,← convolution,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have r' := r.carry hf hd.leaf'
  rw [spot_join hp hd.leaf r,spot_join hp hd.leaf r']
  split
  swap
  · rfl
  rename_i he
  by_cases hs : finger u x c P ∪ (finger u x d Q).image e = univ
  · have aux {K : SimpleGraph V} {i j : V} (hh : PairRoot K u x i j) :
        tally (Duo G (finger u x c P) (finger u x d Q) u K u e) = 0 :=
      sum_eq_zero fun _ _ => if_neg (fun hk => hp.missing hd.leaf hq hh.leaf hh hk he hs)
    rw [aux r,aux r']
  have ht := hd.deck.duo hd.leaf.deg (hp.sound hd.leaf) (hq.sound hd.leaf) hs
  rwa [hd.at_u] at ht

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private def flowAt (G : SimpleGraph V) (u x c : V) (P : Finset V) (H : SimpleGraph V)
    (A : Finset V) (d : V) :=
  tally (fun f => spot G u x c P H d f ∧ P.image f ⊆ A)

private lemma Prong.flow_add (h : Prong G u x c P) (hu : LeafAt G u x) (hv : LeafAt H u x)
    (hp : Piece H A (shell H x)ᶜ) (ht : (shell H x)ᶜ \ A = B) (d : V) :
    tally (spot G u x c P H d) = flowAt G u x c P H A d + flowAt G u x c P H B d := by
  unfold flowAt tally
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : spot G u x c P H d f
  swap
  · simp [hf]
  have hh := (h.anchor hu hv hf.1).2.2
  have hs : P ⊆ finger u x c P :=
    (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))
  have hl := (hf.1.1.image.part hs).linked_part h.conn
  have ht' : P.image f ⊆ B ↔ ¬ P.image f ⊆ A := by
    rw [← ht]
    obtain ⟨i,hi,_⟩ := h.hits
    refine ⟨fun hb h' => (mem_sdiff.mp (hb (mem_image_of_mem _ hi))).2
      (h' (mem_image_of_mem _ hi)),fun hn j hj => mem_sdiff.mpr ⟨hh hj,?_⟩⟩
    intro h'
    exact hn (hl.within hp hh hj h')
  by_cases hk : P.image f ⊆ A <;> simp [hf,ht',hk]

private lemma Prong.flow_move (h : Prong G u x c P) (hu : LeafAt G u x) (hv : LeafAt H u x)
    (hm : CopyPart G (shell G x ∪ A) H f)
    (he : Poles G H u x f) (hi : i ∈ shell G x) :
    flowAt G u x c P G A i = flowAt G u x c P H (A.image f) (f i) := by
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun g => g.trans f,fun g => g.trans f.symm,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro g
  have ht : P.image (E g) ⊆ A.image f ↔ P.image g ⊆ A := by
    have hh : P.image (E g) = (P.image g).image f := by rw [image_image]; rfl
    rw [hh]
    exact ⟨fun ht i hi => (image_test f A _).mp (ht (mem_image_of_mem _ hi)),
      fun ht => image_mono f ht⟩
  rw [ht]
  by_cases hs : P.image g ⊆ A
  swap
  · simp [hs]
  have h₁ (hx : g x = x) (hc : g c = i) (j) (hj : j ∈ finger u x c P) (hgu : g u = u) :
      g j ∈ shell G x ∪ A := by
    rcases mem_insert.mp hj with ej|hj
    · rw [ej]; exact mem_union_left _ (hgu.symm ▸ hu.shell)
    rcases mem_insert.mp hj with ej|hj
    · rw [ej]; exact mem_union_left _ (hx.symm ▸ shell_center G x)
    rcases mem_insert.mp hj with ej|hj
    · rw [ej]; exact mem_union_left _ (hc.symm ▸ hi)
    exact mem_union_right _ (hs (mem_image_of_mem _ hj))
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨⟨hg,hgu⟩,hgc⟩
    have hg' := h₁ (h.anchor hu hu (f := g) ⟨hg,hgu⟩).1 hgc
    exact ⟨⟨fun j hj k hk => (hg _ hj _ hk).trans (hm _ (hg' _ hj hgu) _ (hg' _ hk hgu)),
      (congrArg f hgu).trans he.2.1⟩,congrArg f hgc⟩
  rintro ⟨⟨hg,hgu⟩,hgc⟩
  have hx := (h.anchor hu hv (f := E g) ⟨hg,hgu⟩).1
  have hg₁ := f.injective (show f (g u) = f u from hgu.trans he.2.1.symm)
  have hg₂ := f.injective (show f (g c) = f i from hgc)
  have hg' := h₁ (f.injective (show f (g x) = f x from hx.trans he.2.2.symm)) hg₂
  exact ⟨⟨fun j hj k hk => (hg _ hj _ hk).trans (hm _ (hg' _ hj hg₁) _ (hg' _ hk hg₁)).symm,
    hg₁⟩,hg₂⟩

private lemma Frame.flow_switch (h : Frame G H u x A t f g) (hp : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) (r : PairRoot G u x a b)
    (hs : Prong G u x c P) (hn : ¬ Nonempty (G ≃g H)) :
    let B := (shell G x)ᶜ \ A
    tally (spot G u x c P H (f a)) = flowAt G u x c P G A a + flowAt G u x c P G B b ∧
    tally (spot G u x c P H (f b)) = flowAt G u x c P G A b + flowAt G u x c P G B a := by
  intro B
  have ht' := h.moves hp hd
  have hA : A.image f = A.image t := image_congr (fun _ hi => (h.onLeft _ hi).symm)
  have hB : (shell H x)ᶜ \ A.image f = B.image g := by
    rw [hA,show B.image g = B.image t from image_congr (fun _ hi => (h.onRight _ hi).symm)]
    ext i
    obtain ⟨i,rfl⟩ := t.surjective i
    rw [mem_sdiff,image_test,image_test,← ht'.mem]
    exact mem_sdiff.symm
  have hC : Piece H (A.image f) (shell H x)ᶜ := by rw [hA]; exact ht'.move_piece hp
  have he := h.right.compose h.left.inverse
  have he' : ApartOn (shell G x) (Equiv.refl _) (g.trans f.symm) := by
    obtain ⟨i,hi,hne⟩ := h.differ hp hd hn
    exact ⟨i,hi,fun h => hne ((congrArg f h).trans (f.apply_symm_apply _))⟩
  have ha : g a = f b := f.symm_apply_eq.mp (show f.symm (g a) = b from r.flip he he')
  have hb : g b = f a := f.symm_apply_eq.mp (show f.symm (g b) = a from r.rev.flip he he')
  rw [hs.flow_add hd.leaf hd.leaf' hC hB,hs.flow_add hd.leaf hd.leaf' hC hB,
    hs.flow_move hd.leaf hd.leaf' h.mapLeft h.left r.in_shell,
    hs.flow_move hd.leaf hd.leaf' h.mapLeft h.left r.rev.in_shell,
    hs.flow_move hd.leaf hd.leaf' h.mapRight h.right r.in_shell,
    hs.flow_move hd.leaf hd.leaf' h.mapRight h.right r.rev.in_shell,ha,hb]
  exact ⟨rfl,rfl⟩

private def spotDelta (G : SimpleGraph V) (u x a b : V) (A : Finset V) (c : V) (P : Finset V) : ℤ :=
  (flowAt G u x c P G A a : ℤ) - flowAt G u x c P G A b

private lemma Frame.spotDelta_pair (h : Frame G H u x A t f g) (hp : Piece G A (shell G x)ᶜ)
    (hd : Aligned G H σ U u x) (r : PairRoot G u x a b)
    (hs : Prong G u x c P) (hr : Prong G u x d Q) (hn : ¬ Nonempty (G ≃g H)) :
    let B := (shell G x)ᶜ \ A
    let F := spotDelta G u x a b
    F A c P * F B d Q + F B c P * F A d Q = 0 := by
  intro B F
  have eq := hd.spot_pair r h.left hs hr
  dsimp only at eq
  have hp' := h.flow_switch hp hd r hs hn
  have hq' := h.flow_switch hp hd r hr hn
  rw [hs.flow_add hd.leaf hd.leaf hp rfl,hr.flow_add hd.leaf hd.leaf hp rfl,
    hs.flow_add hd.leaf hd.leaf hp rfl,hr.flow_add hd.leaf hd.leaf hp rfl,
    hp'.1,hp'.2,hq'.1,hq'.2] at eq
  exact cross_terms eq

private def BalancedAt (G : SimpleGraph V) (u x a b : V) (A : Finset V) :=
  ∀ c P, Prong G u x c P → spotDelta G u x a b A c P = 0

private lemma Aligned.balances (hd : Aligned G H σ U u x) (hp : Piece G A (shell G x)ᶜ)
    (ha : A.Nonempty) (hb : ((shell G x)ᶜ \ A).Nonempty)
    (r : PairRoot G u x a b) (hn : ¬ Nonempty (G ≃g H)) :
    BalancedAt G u x a b A ∨ BalancedAt G u x a b ((shell G x)ᶜ \ A) := by
  obtain ⟨t,f,g,h⟩ := hd.frame hp ha hb
  by_cases hA : BalancedAt G u x a b A
  · exact .inl hA
  unfold BalancedAt at hA
  push Not at hA
  obtain ⟨c,P,hs,hh⟩ := hA
  let B := (shell G x)ᶜ \ A
  let F := spotDelta G u x a b
  have ht : F A c P * F B c P + F B c P * F A c P = 0 := h.spotDelta_pair hp hd r hs hs hn
  rw [mul_comm (F B c P)] at ht
  have he : F A c P * F B c P = 0 := by omega
  have hz := (mul_eq_zero.mp he).resolve_left hh
  right
  intro d Q hr
  have hh' : F A c P * F B d Q + F B c P * F A d Q = 0 := h.spotDelta_pair hp hd r hs hr hn
  rw [hz,zero_mul,add_zero] at hh'
  exact (mul_eq_zero.mp hh').resolve_left hh

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

/-- The occurrence is determined by the images of S and lands in T. -/
private structure Uses (S T : Finset V) (R : (V ≃ V) → Prop) : Prop where
  into : ∀ f, R f → S.image f ⊆ T
  same : ∀ f g, (∀ i ∈ S, f i = g i) → (R f ↔ R g)

omit [Fintype V] in
private lemma Uses.add {R : (V ≃ V) → Prop} (h : Uses S T R) (a b : V) :
    Uses (insert a S) (insert b T) (fun f => R f ∧ f a = b) := by
  constructor
  · rintro f ⟨hf,ha⟩
    rw [image_insert,ha]
    exact insert_subset (mem_insert_self _ _) ((h.into _ hf).trans (subset_insert _ _))
  intro f g he
  exact and_congr (h.same _ _ (fun i hi => he _ (mem_insert_of_mem hi)))
    (by rw [he _ (mem_insert_self _ _)])

private lemma Uses.weight {R : (V ≃ V) → Prop} (h : Uses S T R)
    (ha : a ∉ S) (hb : b ∉ T) :
    tally R = Sᶜ.card * tally (fun f => R f ∧ f a = b) := by
  rw [← tally_fiber R (fun f => f.symm b)]
  have h₁ (i : V) (hi : i ∉ S) : tally (fun f => R f ∧ f.symm b = i) =
      tally (fun f => R f ∧ f a = b) := by
    let E : (V ≃ V) ≃ (V ≃ V) :=
      ⟨fun f => (Equiv.swap a i).trans f,fun f => (Equiv.swap a i).trans f,
        by intro; ext; simp,by intro; ext; simp⟩
    apply tally_equiv E
    intro f
    refine and_congr (h.same _ _ (fun j hj => ?_)) ?_
    · change f j = f (Equiv.swap a i j)
      rw [Equiv.swap_apply_of_ne_of_ne (show j ≠ a from fun e => ha (e ▸ hj))
        (show j ≠ i from fun e => hi (e ▸ hj))]
    change f.symm b = i ↔ f (Equiv.swap a i a) = b
    rw [Equiv.swap_apply_left,Equiv.symm_apply_eq,eq_comm]
  have h₂ (i : V) (hi : i ∈ S) : tally (fun f => R f ∧ f.symm b = i) = 0 := by
    apply sum_eq_zero
    intro f _
    refine if_neg fun hh => hb (h.into f hh.1 ?_)
    exact mem_image.mpr ⟨i,hi,(f.symm_apply_eq.mp hh.2).symm⟩
  rw [← sum_add_sum_compl S, sum_eq_zero h₂, zero_add]
  rw [sum_congr (s₁ := Sᶜ) rfl (fun i hi => h₁ i (mem_compl.mp hi)),sum_const,smul_eq_mul]

private def nail (R : (V ≃ V) → Prop) (a b c d : V) :=
  fun f => (R f ∧ f a = c) ∧ f b = d

omit [Fintype V] in
private lemma Uses.nail {R : (V ≃ V) → Prop} (h : Uses S T R) (a b c d : V) :
    Uses (insert b (insert a S)) (insert d (insert c T)) (LeafRec.nail R a b c d) :=
  (h.add a c).add b d

private lemma Uses.unpin {M N : (V ≃ V) → Prop} {T' : Finset V} {k l : V}
    (h : Uses S T M) (h' : Uses S T' N) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b)
    (hc : c ∉ T) (hd : d ∉ T) (hcd : c ≠ d) (hk : k ∉ T') (hl : l ∉ T') (hkl : k ≠ l)
    (he : tally (LeafRec.nail M a b c d) = tally (LeafRec.nail N a b k l)) : tally M = tally N := by
  have hb' : b ∉ insert a S := by simp [hab.symm,hb]
  have hd' : d ∉ insert c T := by simp [hcd.symm,hd]
  have hl' : l ∉ insert k T' := by simp [hkl.symm,hl]
  rw [h.weight ha hc,h'.weight ha hk,(h.add a c).weight hb' hd',(h'.add a k).weight hb' hl']
  exact congrArg (fun w => Sᶜ.card * ((insert a S)ᶜ.card * w)) he

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private def Visit (G : SimpleGraph V) (P A : Finset V) (a b c d : V) :=
  fun f : V ≃ V => P.image f ⊆ A ∧ CopyPart G P G f ∧
    ∀ i ∈ P, (G.Adj i a ↔ G.Adj (f i) c) ∧ (G.Adj i b ↔ G.Adj (f i) d)

omit [Fintype V] in
private lemma uses_visit (G : SimpleGraph V) (P A : Finset V) (a b c d : V) :
    Uses P A (Visit G P A a b c d) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro f g he
  have h₁ : P.image f = P.image g := image_congr he
  unfold Visit CopyPart
  rw [h₁]
  exact and_congr Iff.rfl (and_congr
    ⟨fun h i hi j hj => by rw [← he _ hi,← he _ hj]; exact h _ hi _ hj,
      fun h i hi j hj => by rw [he _ hi,he _ hj]; exact h _ hi _ hj⟩
    ⟨fun h i hi => by rw [← he _ hi]; exact h _ hi,
      fun h i hi => by rw [he _ hi]; exact h _ hi⟩)

omit [Fintype V] in
private lemma Visit.go (h : Visit G P A a b c d f) (hi : i ∈ P) : f i ∈ A :=
  h.1 (mem_image_of_mem _ hi)

omit [Fintype V] in
private lemma Visit.turn (h : Visit G P A a b c d f) : Visit G P A b a d c f :=
  ⟨h.1,h.2.1,fun _ hi => (h.2.2 _ hi).symm⟩

omit [Fintype V] in
private lemma Visit.identity (G : SimpleGraph V) (a b : V) (hp : P ⊆ A) :
    Visit G P A a b a b (Equiv.refl V) :=
  ⟨by simpa using hp,fun _ _ _ _ => Iff.rfl,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

private lemma Visit.positive (G : SimpleGraph V) (a b : V) (hp : P ⊆ A) :
    0 < tally (Visit G P A a b a b) :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl _,mem_univ _,by
    rw [if_pos (Visit.identity G a b hp)]; decide⟩

private def fullPair (a b : V) (A : Finset V) := insert b (insert a A)

omit [Fintype V] in
private lemma fullPair.mem : i ∈ fullPair a b A ↔ i = b ∨ i = a ∨ i ∈ A := by
  simp only [fullPair,mem_insert]

omit [Fintype V] in
private lemma fullPair.sub : A ⊆ fullPair a b A := (subset_insert _ _).trans (subset_insert _ _)

omit [Fintype V] in
private lemma fullPair.rev (a b : V) (A : Finset V) : fullPair a b A = fullPair b a A :=
  insert_comm _ _ _

private def FixedVisit (G : SimpleGraph V) (P A : Finset V) (a b c d : V) :=
  nail (Visit G P A a b c d) a b c d

omit [Fintype V] in
private lemma fixed_uses (G : SimpleGraph V) (P A : Finset V) (a b c d : V) :
    Uses (fullPair a b P) (fullPair c d A) (FixedVisit G P A a b c d) :=
  (uses_visit G P A a b c d).nail _ _ _ _

omit [Fintype V] in
private lemma FixedVisit.copy (h : FixedVisit G P A a b c d f) (he : G.Adj a b ↔ G.Adj c d) :
    CopyPart G (fullPair a b P) G f := by
  have ha := h.1.2
  have hb := h.2
  have hi := h.1.1.2.2
  have ha' (i) (hi' : i ∈ P) : G.Adj a i ↔ G.Adj c (f i) :=
    (G.adj_comm _ _).trans (((hi i hi').1).trans (G.adj_comm _ _))
  have hb' (i) (hi' : i ∈ P) : G.Adj b i ↔ G.Adj d (f i) :=
    (G.adj_comm _ _).trans (((hi i hi').2).trans (G.adj_comm _ _))
  intro i hi₁ j hj
  rcases fullPair.mem.mp hi₁ with e₁|e₁|hi₁ <;>
    rcases fullPair.mem.mp hj with e₂|e₂|hj
  · simp [e₁,e₂]
  · rw [e₁,e₂,ha,hb,G.adj_comm,G.adj_comm d]
    exact he
  · rw [e₁,hb]; exact hb' _ hj
  · rw [e₁,e₂,ha,hb]; exact he
  · simp [e₁,e₂]
  · rw [e₁,ha]; exact ha' _ hj
  · rw [e₂,hb]; exact (hi _ hi₁).2
  · rw [e₂,ha]; exact (hi _ hi₁).1
  exact h.1.1.2.1 _ hi₁ _ hj

omit [Fintype V] in
private lemma build_visit (hp : P.image f ⊆ A) (ha : f a = c) (hb : f b = d)
    (hf : CopyPart G (fullPair a b P) G f) : FixedVisit G P A a b c d f := by
  refine ⟨⟨⟨hp,fun _ hi _ hj => hf _ (fullPair.sub hi) _ (fullPair.sub hj),?_⟩,ha⟩,hb⟩
  intro i hi
  rw [← ha,← hb]
  exact ⟨hf _ (fullPair.sub hi) _ (fullPair.mem.mpr (.inr (.inl rfl))),
    hf _ (fullPair.sub hi) _ (fullPair.mem.mpr (.inl rfl))⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

omit [Fintype V] in
private lemma fullPair.here (a b : V) (P : Finset V) : a ∈ fullPair a b P :=
  fullPair.mem.mpr (.inr (.inl rfl))

omit [Fintype V] in
private lemma fullPair.there (a b : V) (P : Finset V) : b ∈ fullPair a b P :=
  fullPair.mem.mpr (.inl rfl)

omit [Fintype V] in
private lemma fullPair.inner (ha : a ∉ A) (hb : b ∉ A) :
    innerPair (fullPair a b A) a b = A := by
  rw [fullPair.rev]
  exact inner_insert ha hb

private lemma PairRoot.beam_view (r : PairRoot G u x a b) (_s : PairRoot G u x c d)
    (hp : P ⊆ (shell G x)ᶜ) (hh : A ⊆ (shell G x)ᶜ)
    (he : Poles G G u x e) (ha : e a = c) (hb : e b = d) :
    rays G x P G A e = tally (nail (FixedVisit G P A a b c d) u x u x) := by
  have h₁ : fullPair a b P ⊆ shell G x ∪ P :=
    insert_subset (mem_union_left _ r.rev.in_shell)
      (insert_subset (mem_union_left _ r.in_shell) subset_union_right)
  have h₂ (i) (hi : i ∈ shell G x ∪ P) : i ∈ shell G x ∨ i ∈ fullPair a b P :=
    (mem_union.mp hi).imp_right (fun h => fullPair.sub h)
  have h₃ : G.Adj a b ↔ G.Adj c d := by
    rw [← ha,← hb]
    exact he.1.adj _ r.in_shell _ r.rev.in_shell
  have h₄ (i) (hi : i ∈ (shell G x)ᶜ) : ¬ G.Adj i x ∧ ¬ G.Adj i u :=
    ⟨fun he => mem_compl.mp hi (shell_mem.mpr (.inr he.symm)),
      fun he => mem_compl.mp hi (shell_mem.mpr (.inl ((r.leaf _).mp he.symm)))⟩
  unfold rays
  apply congrArg tally
  funext f
  apply propext
  constructor
  · rintro ⟨⟨hf,hf'⟩,hA⟩
    exact ⟨⟨build_visit hA ((hf' _ r.in_shell).trans ha) ((hf' _ r.rev.in_shell).trans hb)
      (fun _ hi _ hj => hf _ (h₁ hi) _ (h₁ hj)),(hf' _ r.leaf.shell).trans he.2.1⟩,
      (hf' _ (shell_center _ _)).trans he.2.2⟩
  rintro ⟨⟨hf,hfu⟩,hfx⟩
  have hfe (i) (hi : i ∈ shell G x) : f i = e i := by
    rcases r.shell_cases hi with rfl|rfl|rfl|rfl
    · exact hfx.trans he.2.2.symm
    · exact hfu.trans he.2.1.symm
    · exact hf.1.2.trans ha.symm
    exact hf.2.trans hb.symm
  have hfc := hf.copy h₃
  have hfs (i) (hi : i ∈ shell G x) (j) (hj : j ∈ shell G x) :
      G.Adj i j ↔ G.Adj (f i) (f j) := by
    rw [hfe _ hi,hfe _ hj]
    exact he.1.adj _ hi _ hj
  have hft (i) (hi : i ∈ fullPair a b P) (j) (hj : j ∈ shell G x) :
      G.Adj i j ↔ G.Adj (f i) (f j) := by
    rcases mem_union.mp (h₁ hi) with hi' | hi'
    · exact hfs _ hi' _ hj
    have hs := h₄ i (hp hi')
    have ht := h₄ (f i) (hh (hf.1.1.go hi'))
    rcases r.shell_cases hj with e'|e'|e'|e'
    · rw [e',hfx]; exact iff_of_false hs.1 ht.1
    · rw [e',hfu]; exact iff_of_false hs.2 ht.2
    · rw [e']; exact hfc _ hi _ (fullPair.here ..)
    rw [e']; exact hfc _ hi _ (fullPair.there ..)
  refine ⟨⟨?_,hfe⟩,hf.1.1.1⟩
  intro i hi j hj
  rcases h₂ i hi with hi'|hi' <;> rcases h₂ j hj with hj'|hj'
  · exact hfs _ hi' _ hj'
  · rw [G.adj_comm,G.adj_comm (f i)]
    exact hft _ hj' _ hi'
  · exact hft _ hi' _ hj'
  exact hfc _ hi' _ hj'

private def TestRun (G : SimpleGraph V) (P : Finset V) (a b : V) :=
  ReachesBoth G P a b ∧ ∀ i ∈ P, 2 ≤ (nbr G (fullPair a b P) i).card

private def EqualVisits (G : SimpleGraph V) (A P : Finset V) (a b : V) :=
  tally (Visit G P A a b a b) = tally (Visit G P A a b b a)

private def ProperTests (G : SimpleGraph V) (A : Finset V) (a b : V) :=
  ∀ P, P ⊂ A → TestRun G P a b → EqualVisits G A P a b

omit [Fintype V] in
private lemma TestRun.safe (h : TestRun G P a b) : SafePair G (fullPair a b P) a b :=
  ⟨fullPair.here ..,fullPair.there ..,fun _ hi ha hb =>
    h.2 _ (((fullPair.mem.mp hi).resolve_left hb).resolve_left ha)⟩

private lemma PairRoot.lit (r : PairRoot G u x a b) (hp : P ⊆ (shell G x)ᶜ) (ht : TestRun G P a b) :
    LitPiece G u x P := by
  have h₁ : innerPair (fullPair a b P) a b = P := fullPair.inner
    (fun h => mem_compl.mp (hp h) r.in_shell) (fun h => mem_compl.mp (hp h) r.rev.in_shell)
  have h₂ : ReachesBoth G (innerPair (fullPair a b P) a b) a b := h₁.symm ▸ ht.1
  have h₃ := r.fit ht.safe (G := G) (fun _ _ _ _ => Iff.rfl) h₂.1
    (by rwa [h₁]) h₂.2.1 h₂.2.2
  rwa [h₁] at h₃

private lemma PairRoot.unskew (r : PairRoot G u x a b) (hp : P ⊆ A) (hs : A ⊆ (shell G x)ᶜ)
    (he : Poles G G u x e) (hen : ApartOn (shell G x) (Equiv.refl _) e)
    (hz : skew G x A e P = 0) : EqualVisits G A P a b := by
  have hi : Poles G G u x (Equiv.refl V) := ⟨reflexive _ _,rfl,rfl⟩
  have h₁ : rays G x P G A (Equiv.refl _) = rays G x P G A e := by unfold skew at hz; omega
  rw [r.beam_view r (hp.trans hs) hs hi (c := a) (d := b) rfl rfl,
      r.beam_view r.rev (hp.trans hs) hs he (r.flip he hen) (r.rev.flip he hen)] at h₁
  have ha : a ∉ A := fun h => mem_compl.mp (hs h) r.in_shell
  have hb : b ∉ A := fun h => mem_compl.mp (hs h) r.rev.in_shell
  have hn (i) (hi : i ∈ shell G x) (hia : i ≠ a) (hib : i ≠ b) : i ∉ fullPair a b A := by
    intro h
    exact mem_compl.mp (hs (((fullPair.mem.mp h).resolve_left hib).resolve_left hia)) hi
  have hu := hn _ r.leaf.shell (pins_mem.mp r.left).1.symm (pins_mem.mp r.rev.left).1.symm
  have hx := hn _ (shell_center G x) r.edge.ne r.rev.edge.ne
  have hm : fullPair a b P ⊆ fullPair a b A := insert_subset_insert _ (insert_subset_insert _ hp)
  apply (uses_visit G P A a b a b).unpin (uses_visit G P A a b b a)
    (fun h => ha (hp h)) (fun h => hb (hp h)) r.ne ha hb r.ne hb ha r.ne.symm
  exact (fixed_uses G P A a b a b).unpin (fixed_uses G P A a b b a)
    (fun h => hu (hm h)) (fun h => hx (hm h)) r.leaf.ne hu hx r.leaf.ne
    (by rwa [fullPair.rev]) (by rwa [fullPair.rev]) r.leaf.ne h₁

private lemma Aligned.tests (hd : Aligned G H σ U u x) (hp : Piece G A (shell G x)ᶜ)
    (r : PairRoot G u x a b) (hB : ReachesBoth G ((shell G x)ᶜ \ A) a b)
    (hn : ¬ Nonempty (G ≃g H)) : ProperTests G A a b := by
  intro P hP ht
  have h₁ := r.lit (hP.1.trans hp.1) ht
  have h₂ := r.full hp.inverse hB hd.thick
  obtain ⟨t,f,g,h⟩ := hd.frame hp (h₁.live.mono hP.1) h₂.live
  have he := h.right.compose h.left.inverse
  obtain ⟨i,hi,hne⟩ := h.differ hp hd hn
  exact r.unskew hP.1 hp.1 he ⟨i,hi,fun h => hne ((congrArg f h).trans (f.apply_symm_apply _))⟩
    (h.silent hp hd r.degree hn h₁ hP h₂)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private def Credits (G : SimpleGraph V) (A : Finset V) (a b : V) :=
  ∀ P ⊆ A, Lobe G P a → ∃ f : V ≃ V, P.image f ⊆ A ∧ CopyPart G P G f ∧
    ∀ i ∈ P, G.Adj i a ↔ G.Adj (f i) b

private def Fair (G : SimpleGraph V) (A : Finset V) (a b : V) :=
  Credits G A a b ∧ Credits G A b a

private lemma BalancedAt.award (hb : BalancedAt G u x a b A) (ha : a ∈ pins G u x)
    (hp : A ⊆ (shell G x)ᶜ) : Credits G A a b := by
  intro P hP hl
  have h := hb a P ⟨hl,ha,hP.trans hp⟩
  have ht : 0 < flowAt G u x a P G A a := by
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl _,mem_univ _,?_⟩
    rw [if_pos]
    · decide
    exact ⟨⟨⟨fun _ _ _ _ => Iff.rfl,rfl⟩,rfl⟩,by simpa using hP⟩
  unfold spotDelta at h
  obtain ⟨f,⟨⟨hf,_⟩,hfa⟩,hf'⟩ := count_pos
    (show 0 < flowAt G u x a P G A b by omega)
  have hs : insert a P ⊆ finger u x a P := (subset_insert _ _).trans (subset_insert _ _)
  have hs' : P ⊆ finger u x a P := (subset_insert _ _).trans hs
  exact ⟨f,hf',fun _ hi _ hj => hf _ (hs' hi) _ (hs' hj),fun _ hi =>
    hfa ▸ hf _ (hs' hi) _ (hs (mem_insert_self _ _))⟩

private lemma BalancedAt.fair (hb : BalancedAt G u x a b A) (r : PairRoot G u x a b)
    (hp : A ⊆ (shell G x)ᶜ) : Fair G A a b := by
  have hb' : BalancedAt G u x b a A := by
    intro c P h
    have h' := hb c P h
    unfold spotDelta at *
    omega
  exact ⟨hb.award r.left hp,hb'.award r.rev.left hp⟩

omit [Fintype V] in
private lemma TestRun.rev (h : TestRun G A a b) : TestRun G A b a :=
  ⟨⟨h.1.1,h.1.2.symm⟩,fun i hi => by rw [fullPair.rev]; exact h.2 i hi⟩

private lemma ProperTests.rev (h : ProperTests G A a b) : ProperTests G A b a := by
  intro P hp ht
  have hh (c d : V) : tally (Visit G P A b a c d) = tally (Visit G P A a b d c) :=
    tally_equiv (Equiv.refl _) fun _ => ⟨fun h => h.turn,fun h => Visit.turn h⟩
  unfold EqualVisits
  rw [hh,hh]
  exact h P hp ht.rev

private lemma EqualVisits.flip (h : EqualVisits G A P a b) (hs : P ⊆ A) :
    ∃ f, Visit G P A a b b a f := by
  apply count_pos
  unfold EqualVisits at h
  rw [← h]
  exact Visit.positive _ _ _ hs

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private def OutsideLink (G : SimpleGraph V) (A : Finset V) (a b : V) :=
  ∃ E, Linked G E ∧ a ∈ E ∧ b ∉ E ∧ Disjoint E A ∧ Door G E b

private lemma outside_contact (hn : ¬ HasK4Minor G) (hb : b ∉ U) (h : OutsideLink G U a b)
    (hP : P ⊆ U) (hQ : Q ⊆ U) (hp : ReachesBoth G P a b)
    (hq : ReachesBoth G Q a b) (hd : Disjoint P Q) (hc : Contact G P Q) : False := by
  obtain ⟨E,hE,ha,hb',h₁,hbE⟩ := h
  have h₂ : Disjoint ({b} : Finset V) U := disjoint_singleton_left.mpr hb
  have h₃ : Disjoint E {b} := disjoint_singleton_right.mpr hb'
  obtain ⟨i,hi,hia⟩ := hp.2.1
  obtain ⟨j,hj,hja⟩ := hq.2.1
  obtain ⟨k,hk,hkb⟩ := hp.2.2
  obtain ⟨l,hl,hlb⟩ := hq.2.2
  exact hn (four_parts hp.1 hq.1 (linked_one G b) hd (h₂.mono_right hP).symm
    (h₂.mono_right hQ).symm (h₁.mono_right hP) (h₁.mono_right hQ) h₃ hc
    ⟨_,hk,_,mem_singleton_self _,hkb⟩ ⟨_,hl,_,mem_singleton_self _,hlb⟩
    hi hj (mem_singleton_self _) hE ⟨_,ha,hia.symm⟩ ⟨_,ha,hja.symm⟩ hbE)

private lemma outside_barrier (hn : ¬ HasK4Minor G) (hb : b ∉ U) (h : OutsideLink G U a b)
    (hu : ReachesBoth G U a b) :
    ∃ z ∈ U, ∀ T ⊆ U, ReachesBoth G T a b → z ∈ T := by
  by_contra! hnz
  obtain ⟨i,hi,hia⟩ := hu.2.1
  obtain ⟨T,hT,hT',hi'⟩ := hnz i hi
  let W := U.powerset.filter fun S => Linked G S ∧ i ∈ S ∧
    ∃ B ⊆ U, ReachesBoth G B a b ∧ Disjoint S B
  have hw : ({i} : Finset V) ∈ W := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),linked_one _ _,mem_singleton_self _,
      T,hT,hT',disjoint_singleton_left.mpr hi'⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image W Finset.card ⟨_,hw⟩
  obtain ⟨hs,hl,hiS,B,hB,hB',hdis⟩ := mem_filter.mp hs
  have hs := mem_powerset.mp hs
  have maximal (v) (hv : v ∈ S) (w) (hw : w ∈ U) (hw' : w ∉ S) (hvw : G.Adj v w)
      (D) (hD : D ⊆ U) (hD' : ReachesBoth G D a b) (hd : Disjoint S D) : w ∈ D := by
    by_contra hh
    have h₁ : insert w S ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hs),
      hl.insert_vertex hv hvw,mem_insert_of_mem hiS,D,hD,hD',disjoint_insert_left.mpr ⟨hh,hd⟩⟩
    have h₂ := hmax _ h₁
    rw [card_insert_of_notMem hw'] at h₂
    omega
  obtain ⟨p,hp,hpa⟩ := hB'.2.1
  obtain ⟨q,hq,hqb⟩ := hB'.2.2
  obtain ⟨Q,hQ,hq'⟩ := linked_minimal hB'.1 hp hq
  have hQ' : ReachesBoth G Q a b := ⟨hq'.1,⟨p,hq'.2.1,hpa⟩,q,hq'.2.2.1,hqb⟩
  have h₀ := hQ.trans hB
  have hd := hdis.mono_right hQ
  obtain ⟨s,hs',z,hz,hz',hsz⟩ := hu.1.out hs hiS (hB hp) (disjoint_right.mp hdis hp)
  have hzQ := maximal s hs' z hz hz' hsz Q h₀ hQ' hd
  have hbs : ¬ Door G S b := fun hh => outside_contact hn hb h hs h₀
    ⟨hl,⟨i,hiS,hia⟩,hh⟩ hQ' hd ⟨s,hs',z,hzQ,hsz⟩
  have unique (v) (hv : v ∈ S) (w) (hw : w ∈ U) (hw' : w ∉ S) (hvw : G.Adj v w) :
      w = z := by
    by_contra hwz
    have hwQ := maximal _ hv _ hw hw' hvw Q h₀ hQ' hd
    obtain ⟨E,hE,ha,_,hE',l,hl',he⟩ := h
    let L : Finset V := insert b E
    have hlL : Linked G L := hE.insert_vertex hl' he
    have htL : Disjoint L U := disjoint_insert_left.mpr ⟨hb,hE'⟩
    have hxa : Door G L p := ⟨a,mem_insert_of_mem ha,hpa.symm⟩
    have hxb : Door G L q := ⟨b,mem_insert_self _ _,hqb.symm⟩
    have hxi : Door G L i := ⟨a,mem_insert_of_mem ha,hia.symm⟩
    apply hn
    rcases hq'.split hwQ hzQ hwz with ht|ht
    · exact ht.four hl hd (htL.mono_right h₀) (htL.mono_right hs)
        ⟨v,hv,hvw⟩ ⟨s,hs',hsz⟩ hiS hlL hxa hxb hxi
    exact ht.four hl hd (htL.mono_right h₀) (htL.mono_right hs)
      ⟨s,hs',hsz⟩ ⟨v,hv,hvw⟩ hiS hlL hxa hxb hxi
  obtain ⟨D,hD,hD',hzD⟩ := hnz _ hz
  have hd' : Disjoint S D := by
    by_contra hh
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hh
    obtain ⟨w,hw,hwb⟩ := hD'.2.2
    have hw' := hD'.1 (· ∈ S) _ hv' hv (by
      intro c _ d hd hcd hc
      by_contra hh
      exact hzD (unique _ hc _ (hD hd) hh hcd ▸ hd)) w hw
    exact hbs ⟨w,hw',hwb⟩
  exact hzD (maximal _ hs' _ hz hz' hsz D hD hD' hd')

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {K : SimpleGraph V}

private structure Run (G : SimpleGraph V) (A : Finset V) (a b : V) : Prop where
  ne : a ≠ b
  left : a ∉ A
  right : b ∉ A
  out : ∀ S ⊆ A, S.Nonempty → ∀ z ∈ fullPair a b A, z ∉ S →
    ∃ i ∈ S, ∃ j ∈ fullPair a b A, j ∉ S ∧ j ≠ z ∧ G.Adj i j

private lemma Run.rev (h : Run G A a b) : Run G A b a := by
  refine ⟨h.ne.symm,h.right,h.left,?_⟩
  rw [fullPair.rev]
  exact h.out

private lemma Run.step (h : Run G A a b) (hp : Piece G P A) : Run G P a b := by
  refine ⟨h.ne,fun hi => h.left (hp.1 hi),fun hi => h.right (hp.1 hi),?_⟩
  intro S hs hne z hz hz'
  have hi : fullPair a b P ⊆ fullPair a b A := insert_subset_insert _ (insert_subset_insert _ hp.1)
  obtain ⟨i,hi',j,hj,hj',hj'',he⟩ := h.out S (hs.trans hp.1) hne z (hi hz) hz'
  refine ⟨i,hi',j,fullPair.mem.mpr ?_,hj',hj'',he⟩
  exact (fullPair.mem.mp hj).imp_right (Or.imp_right fun hv => hp.2 _ (hs hi') _ hv he)

private lemma Run.left_door (h : Run G A a b) (ha : A.Nonempty) : Door G A a := by
  obtain ⟨i,hi,j,hj,h₁,h₂,he⟩ := h.out A (Finset.Subset.refl _) ha b (fullPair.there ..) h.right
  exact ⟨_,hi,((fullPair.mem.mp hj).resolve_left h₂).resolve_right h₁ ▸ he⟩

private lemma Run.degree (h : Run G A a b) (hi : i ∈ A) :
    2 ≤ (nbr G (fullPair a b A) i).card := by
  have hs := singleton_subset_iff.mpr hi
  have hh := h.out _ hs (singleton_nonempty _)
  obtain ⟨i',hi',j,hj,hn,_,he⟩ := hh _ (fullPair.here ..) (fun ht => h.left (hs ht))
  obtain ⟨i'',hi'',k,hk,_,hne,he'⟩ := hh _ hj hn
  exact at_least_two hk hj hne (mem_singleton.mp hi'' ▸ he') (mem_singleton.mp hi' ▸ he)

private lemma Run.test (h : Run G A a b) (ha : A.Nonempty) (hl : Linked G A) : TestRun G A a b :=
  ⟨⟨hl,h.left_door ha,h.rev.left_door ha⟩,fun _ hi => h.degree hi⟩

private lemma Run.pure (h : Run G A a b) (hk : SameInside G K a b) (hz : z ∈ A)
    (hS : Piece K S ((fullPair a b A).erase z)) (h₁ : S.Nonempty) : a ∈ S ∨ b ∈ S := by
  by_contra! hh
  have hs : S ⊆ A := by
    intro i hi
    exact ((fullPair.mem.mp (mem_erase.mp (hS.1 hi)).2).resolve_left (fun e =>
      hh.2 (e ▸ hi))).resolve_left (fun e => hh.1 (e ▸ hi))
  obtain ⟨i,hi,j,hj,hj',hj'',he⟩ := h.out _ hs h₁ z (fullPair.sub hz)
    (fun hi => (mem_erase.mp (hS.1 hi)).1 rfl)
  exact hj' (hS.2 i hi j (mem_erase.mpr ⟨hj'',hj⟩)
    ((hk _ (fun e => hh.1 (e ▸ hi)) (fun e => hh.2 (e ▸ hi)) _).mp he))

private lemma Run.thick (h : Run G A a b) (hk : SameInside G K a b)
    (ha : 2 ≤ (nbr G A a).card) (hb : 2 ≤ (nbr G A b).card) : Thick K (fullPair a b A) := by
  have same (i) (hi : i ∈ A) := hk i (fun e => h.left (e ▸ hi)) (fun e => h.right (e ▸ hi))
  have edge (i) : nbr G A i ⊆ nbr K (fullPair a b A) i := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨fullPair.sub hj,((same _ hj _).mp he.symm).symm⟩
  intro i hi
  rcases fullPair.mem.mp hi with e|e|hi
  · rw [e]; exact hb.trans (card_le_card (edge _))
  · rw [e]; exact ha.trans (card_le_card (edge _))
  exact (h.degree hi).trans (card_le_card fun j hj =>
    mem_filter.mpr ⟨(mem_filter.mp hj).1,(same _ hi j).mp (mem_filter.mp hj).2⟩)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private lemma Uses.put {M : (V ≃ V) → Prop} (h : Uses S T M) (ha : a ∉ S) (hb : b ∉ T)
    (he : ∃ f, M f) : ∃ f, M f ∧ f a = b := by
  obtain ⟨f,hf⟩ := he
  have hp : 0 < tally M := by
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨f,mem_univ _,?_⟩
    rw [if_pos hf]; decide
  rw [h.weight ha hb] at hp
  apply count_pos
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero,mul_zero] at hp
  exact (lt_irrefl _ hp)

private lemma EqualVisits.fix (h : EqualVisits G A P a b) (r : Run G A a b) (ht : P ⊆ A) :
    ∃ f, FixedVisit G P A a b b a f := by
  have hp := uses_visit G P A a b b a
  have ha : a ∉ P := fun h => r.left (ht h)
  have hb : b ∉ P := fun h => r.right (ht h)
  exact (hp.add a b).put (b := a) (a := b) (by simp [hb,r.ne.symm])
    (by simp [r.left,r.ne]) (hp.put ha r.right (h.flip ht))

omit [Fintype V] in
private lemma fullPair.mk (ha : a ∈ S) (hb : b ∈ S) : fullPair a b (innerPair S a b) = S := by
  ext i
  rw [fullPair.mem,inner_iff]
  constructor
  · rintro (rfl|rfl|h)
    · exact hb
    · exact ha
    exact h.1
  intro hi
  by_cases h : i = b
  · exact .inl h
  by_cases h' : i = a
  · exact .inr (.inl h')
  exact .inr (.inr ⟨hi,h',h⟩)

omit [Fintype V] in
private lemma Divide.subtest (h : Divide K T L R a b z) (p : Route K T P a b)
    (hK : Thick K T) (hl : Linked K (innerPair T a b))
    (hk : SameInside G K a b) :
    innerPair (P ∪ L) a b ⊂ innerPair T a b ∧ TestRun G (innerPair (P ∪ L) a b) a b := by
  obtain ⟨hP,hP'⟩ := h.panel p hK
  have h₁ : ReachesBoth K (innerPair (P ∪ L) a b) a b := by
    refine ⟨h.core_panel p hl,?_,?_⟩
    · obtain ⟨i,hi,he⟩ := p.first_step (h.inside p) h.no_direct
      exact ⟨i,inner_iff.mpr ⟨mem_union_left _ (inner_iff.mp hi).1,(inner_iff.mp hi).2⟩,he.symm⟩
    obtain ⟨i,hi,he⟩ := p.rev.first_step (h.rev.inside p.rev) h.rev.no_direct
    rw [inner_symm] at hi
    exact ⟨i,inner_iff.mpr ⟨mem_union_left _ (inner_iff.mp hi).1,(inner_iff.mp hi).2⟩,he.symm⟩
  refine ⟨⟨fun _ hi => inner_iff.mpr ⟨hP.1 (inner_iff.mp hi).1,(inner_iff.mp hi).2⟩,?_⟩,
    hk.symm.bridge h₁,?_⟩
  · intro hs'
    apply hP.2
    intro i hi
    by_cases hi' : i = a
    · exact hi'.symm ▸ hP'.1
    by_cases hi'' : i = b
    · exact hi''.symm ▸ hP'.2.1
    exact (inner_iff.mp (hs' (inner_iff.mpr ⟨hi,hi',hi''⟩))).1
  intro i hi
  obtain ⟨hi,ha,hb⟩ := inner_iff.mp hi
  rw [fullPair.mk hP'.1 hP'.2.1]
  exact (hP'.2.2 _ hi ha hb).trans (card_le_card fun j hj =>
    mem_filter.mpr ⟨(mem_filter.mp hj).1,(hk i ha hb _).mpr (mem_filter.mp hj).2⟩)

private lemma ProperTests.pass (h : ProperTests G A a b) (r : Run G A a b)
    (hA : A = innerPair T a b) (hk : SameInside G K a b)
    (ha : a ∈ S) (hb : b ∈ S) (ha' : a ∈ T) (hb' : b ∈ T)
    (ht : innerPair S a b ⊂ innerPair T a b ∧ TestRun G (innerPair S a b) a b) :
    ∃ f, Passage K S K T a b b a f := by
  have hs : innerPair S a b ⊂ A := by rw [hA]; exact ht.1
  obtain ⟨f,hf⟩ := (h _ hs ht.2).fix r hs.1
  have hc := hf.copy (G.adj_comm _ _)
  rw [fullPair.mk ha hb] at hc
  have hh := (fixed_uses G _ _ _ _ _ _).into f hf
  rw [fullPair.mk ha hb,fullPair.rev b a,hA,fullPair.mk ha' hb'] at hh
  exact ⟨f,hk.switch hc hf.1.2 hf.2,fun _ hi => hh (mem_image_of_mem _ hi),hf.1.2,hf.2⟩

omit [Fintype V] in
private lemma Visit.full (h : Moves G (fullPair a b A) G (fullPair a b A) f)
    (ha : f a = b) (hb : f b = a) (ha' : a ∉ A) (hb' : b ∉ A) :
    Visit G A A a b b a f := by
  refine (build_visit ?_ ha hb h.adj).1.1
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hv := fullPair.mem.mp ((h.mem _).mp (fullPair.sub hj))
  have hv' := hv.resolve_left fun e => ha' (f.injective (e.trans ha.symm) ▸ hj)
  exact hv'.resolve_left fun e => hb' (f.injective (e.trans hb.symm) ▸ hj)

private lemma Run.reverse_high (h : Run G A a b) (hm : ¬ HasK4Minor G) (hx : OutsideLink G A a b)
    (hW : A.Nonempty) (hl : Linked G A) (ht : ProperTests G A a b)
    (ha : 2 ≤ (nbr G A a).card) (hb : 2 ≤ (nbr G A b).card) :
    ∃ f, Visit G A A a b b a f := by
  let K := noChord G a b
  let T := fullPair a b A
  have hk : SameInside G K a b := noChord.inside _ _ _
  have hd : Thick K T := h.thick hk ha hb
  have ha' : a ∈ T := fullPair.here ..
  have hb' : b ∈ T := fullPair.there ..
  have hA : A = innerPair T a b := (fullPair.inner h.left h.right).symm
  have hT := (h.test hW hl).1
  obtain ⟨z,hz,hz'⟩ := outside_barrier hm h.right hx hT
  have hz₀ : z ∈ innerPair T a b := hA ▸ hz
  have hz₁ := inner_iff.mp hz₀
  rw [hA] at hz' hT
  obtain ⟨L,R,k⟩ := (hk.separate (noChord.missing _ _ _) h.ne hz').split hz₁.1 ha' hb'
    hz₁.2.1.symm hz₁.2.2.symm
  have hL := k.left_link (fun _ hs hw => h.pure hk hz hs hw)
  have hR := k.rev.left_link (fun _ hs hw => (h.pure hk hz hs hw).symm)
  have h₁ := hk.bridge hT
  have hc : Linked K T := by
    obtain ⟨i,hi,he⟩ := h₁.2.1
    obtain ⟨j,hj,he'⟩ := h₁.2.2
    have hv := (h₁.1.insert_vertex hi he).insert_vertex (mem_insert_of_mem hj) he'
    rw [← hA] at hv
    exact hv
  have hs : Trials K T L R K T a b b a := by
    intro P p
    exact ⟨ht.pass h hA hk (mem_union_left _ p.safe.1) (mem_union_left _ p.safe.2.1) ha' hb'
        (k.subtest p hd h₁.1 hk),
      ht.rev.pass h.rev (by rwa [inner_symm]) hk.rev
        (mem_union_left _ p.safe.2.1) (mem_union_left _ p.safe.1) hb' ha'
        (k.rev.subtest p.rev hd (by rw [inner_symm]; exact h₁.1) hk.rev) |>.imp fun _ h => h.rev⟩
  obtain ⟨f,hf,hfa,hfb⟩ := k.reflect hL hR hc hs
  exact ⟨f,Visit.full ⟨hf.mem,hk.symm.switch hf.adj hfa hfb⟩ hfa hfb h.left h.right⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

omit [Fintype V] in
private lemma Visit.done (h : Visit G P A a b c d f) (he : P.card = A.card) :
    P.image f = A :=
  eq_of_subset_of_card_le h.1 (by rw [card_image_of_injective _ f.injective,he])

omit [Fintype V] in
private lemma Visit.back (h : Visit G P A a b c d f) (he : P.card = A.card) :
    Visit G A P c d a b f.symm := by
  have hk := h.2.1.image.inverse
  rw [h.done he] at hk
  refine ⟨hk.image.le,hk.adj,?_⟩
  intro i hi
  have ht := h.2.2 _ ((hk.mem _).mp hi)
  rw [f.apply_symm_apply] at ht
  exact ⟨ht.1.symm,ht.2.symm⟩

omit [Fintype V] in
private lemma Visit.concat {v w : V} (h : Visit G P A a b c d f) (h' : Visit G A B c d v w g) :
    Visit G P B a b v w (f.trans g) := by
  refine ⟨?_,fun i hi j hj =>
    (h.2.1 i hi j hj).trans (h'.2.1 _ (h.go hi) _ (h.go hj)),fun i hi =>
    ⟨(h.2.2 _ hi).1.trans (h'.2.2 _ (h.go hi)).1,(h.2.2 _ hi).2.trans (h'.2.2 _ (h.go hi)).2⟩⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h'.go (h.go hj)

private lemma Visit.equal (h : Visit G A A a b b a f) (P : Finset V) : EqualVisits G A P a b := by
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun g => g.trans f,fun g => g.trans f.symm,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro g
  refine ⟨fun h' => h'.concat h,fun h' => ?_⟩
  have ht := h'.concat (h.back rfl)
  change Visit _ _ _ _ _ _ _ (E.symm (E g)) at ht
  rwa [E.symm_apply_apply] at ht

omit [Fintype V] in
private lemma Visit.join (hp : Piece G P S) (hq : Piece G Q S) (ha : Piece G A S)
    (hb : Piece G B S) (hd : Disjoint P Q) (hd' : Disjoint A B)
    (hf : Visit G P A a b b a f) (hg : Visit G Q B a b b a g) :
    ∃ e, Visit G (P ∪ Q) (A ∪ B) a b b a e := by
  let k (i) := if i ∈ P then f i else g i
  have h₁ (i) (hi : i ∈ P) : k i = f i := if_pos hi
  have h₂ (i) (hi : i ∈ Q) : k i = g i := if_neg (disjoint_right.mp hd hi)
  have h₃ (i) (hi : i ∈ P) (j) (hj : j ∈ Q) : k i ≠ k j := by
    rw [h₁ i hi,h₂ j hj]
    exact fun e => disjoint_left.mp hd' (hf.go hi) (e.symm ▸ hg.go hj)
  have hinj (i) (hi : i ∈ P ∪ Q) (j) (hj : j ∈ P ∪ Q) (he : k i = k j) : i = j := by
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [h₁ _ hi,h₁ _ hj] at he; exact f.injective he
    · exact (h₃ _ hi _ hj he).elim
    · exact (h₃ _ hj _ hi he.symm).elim
    rw [h₂ _ hi,h₂ _ hj] at he; exact g.injective he
  obtain ⟨e,he⟩ := restrict_perm k hinj
  have h₄ (i) (hi : i ∈ P) : e i = f i := (he _ (mem_union_left _ hi)).trans (h₁ _ hi)
  have h₅ (i) (hi : i ∈ Q) : e i = g i := (he _ (mem_union_right _ hi)).trans (h₂ _ hi)
  refine ⟨e,?_,?_,?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    rcases mem_union.mp hv with h|h
    · rw [h₄ _ h]; exact mem_union_left _ (hf.go h)
    rw [h₅ _ h]; exact mem_union_right _ (hg.go h)
  · intro i hi j hj
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [h₄ _ hi,h₄ _ hj]; exact hf.2.1 _ hi _ hj
    · rw [h₄ _ hi,h₅ _ hj]
      exact iff_of_false (hp.no_cross hq hd hi hj) (ha.no_cross hb hd' (hf.go hi) (hg.go hj))
    · rw [h₅ _ hi,h₄ _ hj]
      exact iff_of_false (hq.no_cross hp hd.symm hi hj)
        (hb.no_cross ha hd'.symm (hg.go hi) (hf.go hj))
    rw [h₅ _ hi,h₅ _ hj]; exact hg.2.1 _ hi _ hj
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · rw [h₄ _ hi]; exact hf.2.2 _ hi
  rw [h₅ _ hi]; exact hg.2.2 _ hi

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private lemma visit_add (h : Piece G B A) (hp : P.Nonempty) (hl : Linked G P) (a b c d : V) :
    tally (Visit G P A a b c d) =
      tally (Visit G P B a b c d) + tally (Visit G P (A \ B) a b c d) := by
  obtain ⟨i,hi⟩ := hp
  unfold tally
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : Visit G P A a b c d f
  swap
  · have h₁ : ¬ Visit G P B a b c d f := fun h' => hf ⟨h'.1.trans h.1,h'.2⟩
    have h₂ : ¬ Visit G P (A \ B) a b c d f := fun h' => hf ⟨h'.1.trans h.inverse.1,h'.2⟩
    simp [hf,h₁,h₂]
  have hv := hf.2.1.image.linked_part hl
  by_cases he : f i ∈ B
  · have h₁ : Visit G P B a b c d f :=
      ⟨hv.within h hf.1 (mem_image_of_mem _ hi) he,hf.2⟩
    have h₂ : ¬ Visit G P (A \ B) a b c d f := fun h' => (mem_sdiff.mp (h'.go hi)).2 he
    simp [hf,h₁,h₂]
  have h₁ : ¬ Visit G P B a b c d f := fun h' => he (h'.go hi)
  have h₂ : Visit G P (A \ B) a b c d f :=
    ⟨hv.within h.inverse hf.1 (mem_image_of_mem _ hi) (mem_sdiff.mpr ⟨hf.go hi,he⟩),hf.2⟩
  simp [hf,h₁,h₂]

private lemma EqualVisits.cancel (h : EqualVisits G A P a b) (ht : TestRun G P a b)
    (hp : Piece G B A) (hf : Visit G B B a b b a f) :
    EqualVisits G (A \ B) P a b := by
  obtain ⟨i,hi,_⟩ := ht.1.2.1
  have he := hf.equal P
  unfold EqualVisits at *
  rw [visit_add hp ⟨i,hi⟩ ht.1.1,visit_add hp ⟨i,hi⟩ ht.1.1 a b b a,he] at h
  exact Nat.add_left_cancel h

private def TotalTests (G : SimpleGraph V) (A : Finset V) (a b : V) :=
  ∀ P ⊆ A, TestRun G P a b → EqualVisits G A P a b

private lemma TotalTests.extract (h : TotalTests G A a b) (hr : Run G A a b) (ha : A.Nonempty) :
    ∃ B, Piece G B A ∧ B.Nonempty ∧ ∃ f, Visit G B B a b b a f := by
  let S := A.powerset.filter fun P => Linked G P ∧ Piece G P A ∧ P.Nonempty
  have hS (P : Finset V) (hl : Linked G P) (hp : Piece G P A) (hne : P.Nonempty) :
      P ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hp.1,hl,hp,hne⟩
  obtain ⟨i,hi⟩ := ha
  obtain ⟨P,hi',hl,hp⟩ := component_at G hi
  obtain ⟨B,hb,hm⟩ := exists_max_image S Finset.card ⟨P,hS P hl hp ⟨_,hi'⟩⟩
  obtain ⟨_,hB,hq,hn⟩ := mem_filter.mp hb
  obtain ⟨f,hf⟩ := (h B hq.1 ((hr.step hq).test hn hB)).flip hq.1
  obtain ⟨j,hj⟩ := id hn
  obtain ⟨C,hj',hC,hp'⟩ := component_at G (hf.go hj)
  have ht := (hf.2.1.image.linked_part hB).within hp' hf.1 (mem_image_of_mem f hj) hj'
  have he : B.card = C.card := le_antisymm
    (by simpa only [card_image_of_injective _ f.injective] using card_le_card ht)
    (hm _ (hS _ hC hp' ⟨_,hj'⟩))
  have hh : Visit G B C a b b a f := ⟨ht,hf.2⟩
  rcases hq.aligned hp' hB hC with h₁|h₁
  · subst C; exact ⟨B,hq,hn,f,hh⟩
  obtain ⟨e,he⟩ := Visit.join hq hp' hp' hq h₁ h₁.symm hh (hh.back he).turn
  rw [union_comm C B] at he
  exact ⟨B ∪ C,hq.union_piece hp',hn.mono subset_union_left,e,he⟩

private lemma TotalTests.reverse (h : TotalTests G A a b) (hr : Run G A a b) :
    ∃ f, Visit G A A a b b a f := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
      exact ⟨Equiv.refl V,by simp [Visit,CopyPart]⟩
    obtain ⟨B,hp,hb,f,hf⟩ := h.extract hr ha
    have ht : TotalTests G (A \ B) a b := fun P hP ht =>
      (h _ (hP.trans sdiff_subset) ht).cancel ht hp hf
    have hs : A \ B ⊂ A := by
      obtain ⟨i,hi⟩ := hb
      exact ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh (hp.1 hi))).2 hi⟩
    obtain ⟨g,hg⟩ := ih _ hs ht (hr.step hp.inverse)
    obtain ⟨e,he⟩ := Visit.join hp hp.inverse hp hp.inverse
      Finset.disjoint_sdiff Finset.disjoint_sdiff hf hg
    rw [union_sdiff_of_subset hp.1] at he
    exact ⟨e,he⟩

private lemma ProperTests.disconnected (h : ProperTests G A a b) (hr : Run G A a b)
    (hn : ¬ Linked G A) : ∃ f, Visit G A A a b b a f := by
  apply TotalTests.reverse _ hr
  intro P hp ht
  exact h _ ⟨hp,fun hh => hn ((Finset.Subset.antisymm hp hh) ▸ ht.1.1)⟩ ht

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

/-- A unique neighbor of the endpoint within the part. -/
private def Sole (G : SimpleGraph V) (A : Finset V) (a c : V) :=
  c ∈ A ∧ ∀ i ∈ A, G.Adj i a ↔ i = c

private lemma Sole.edge (h : Sole G A a c) : G.Adj c a := (h.2 _ h.1).mpr rfl

private lemma sole_of_one (h : Door G A a) (ht : (nbr G A a).card ≤ 1) :
    ∃ c, Sole G A a c := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,fun i hi => ⟨fun hh => card_le_one_iff.mp ht
    (mem_filter.mpr ⟨hi,hh.symm⟩) (mem_filter.mpr ⟨hc,he.symm⟩),fun e => e.symm ▸ he⟩⟩

private lemma Sole.force (ha : Sole G A a c) (hb : Sole G A b d) (hc : c ∈ P)
    (hf : P.image f ⊆ A)
    (he : ∀ i ∈ P, G.Adj i a ↔ G.Adj (f i) b) : f c = d :=
  (hb.2 _ (hf (mem_image_of_mem _ hc))).mp ((he _ hc).mp ha.edge)

private lemma Sole.pull (ha : Sole G A a c) (hb : Sole G A b d) (hp : P ⊆ A)
    (hf : P.image f ⊆ A) (hd : f c = d) (hi : i ∈ P) :
    G.Adj i a ↔ G.Adj (f i) b := by
  rw [ha.2 _ (hp hi),hb.2 _ (hf (mem_image_of_mem _ hi)),← hd]
  exact f.injective.eq_iff.symm

private lemma Sole.undo (ha : Sole G A a c) (hb : Sole G A b d)
    (hf : Moves G A G A f) (hl : f c = d) (hr : f d = c) :
    Visit G A A a b b a f :=
  ⟨hf.image.le,hf.adj,fun _ hi => ⟨ha.pull hb (Finset.Subset.refl _) hf.image.le hl hi,
    hb.pull ha (Finset.Subset.refl _) hf.image.le hr hi⟩⟩

private lemma two_paths (hl : Linked G A) (ha : a ∉ A) (ht : 2 ≤ (nbr G A a).card) :
    ∃ P ⊆ A, Lobe G P a ∧ 2 ≤ (nbr G P a).card := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp ht
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨P,hp,h⟩ := linked_minimal hl hi hj
  have endpoint (i j : V) (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j) (he : G.Adj a i) :
      2 ≤ (nbr G (insert a P) i).card := by
    obtain ⟨v,hv,w,hw,_,hvw⟩ := h.1.out (singleton_subset_iff.mpr hi) (mem_singleton_self _)
      hj (fun h => hne (mem_singleton.mp h).symm)
    exact at_least_two (mem_insert_self _ _) (mem_insert_of_mem hw)
      (fun e => ha (e.symm ▸ hp hw)) he.symm (mem_singleton.mp hv ▸ hvw)
  refine ⟨P,hp,⟨h.1,⟨_,h.2.1,hi'.symm⟩,?_⟩,at_least_two h.2.1 h.2.2.1 hij hi' hj'⟩
  intro k hk
  by_cases h₁ : k = i
  · rw [h₁]; exact endpoint _ _ h.2.1 h.2.2.1 hij hi'
  by_cases h₂ : k = j
  · rw [h₂]; exact endpoint _ _ h.2.2.1 h.2.1 hij.symm hj'
  exact (h.deg hk h₁ h₂).trans (card_le_card (nbr_le _ _ (subset_insert _ _)))

private lemma Credits.high (h : Credits G A a b) (hl : Linked G A) (ha : a ∉ A)
    (ht : 2 ≤ (nbr G A a).card) : 2 ≤ (nbr G A b).card := by
  obtain ⟨P,hp,hP,hh⟩ := two_paths hl ha ht
  obtain ⟨f,hf,_,he⟩ := h P hp hP
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hh
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact at_least_two (hf (mem_image_of_mem _ hi)) (hf (mem_image_of_mem _ hj))
    (f.injective.ne hij) ((he _ hi).mp hi'.symm).symm ((he _ hj).mp hj'.symm).symm

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private structure Strip (G : SimpleGraph V) (A D : Finset V) (a b c d : V) : Prop where
  left : Sole G A a c
  right : Sole G A b d
  ne : c ≠ d
  inner : D = innerPair A c d

private lemma Strip.rev (h : Strip G A D a b c d) : Strip G A D b a d c :=
  ⟨h.right,h.left,h.ne.symm,by rw [inner_symm,h.inner]⟩

private lemma Strip.mk_full (h : Strip G A D a b c d) : fullPair c d D = A := by
  rw [h.inner]
  exact fullPair.mk h.left.1 h.right.1

private lemma Strip.down (h : Strip G A D a b c d) (hi : i ∈ D) : i ∈ A ∧ i ≠ c ∧ i ≠ d :=
  inner_iff.mp (h.inner ▸ hi)

private lemma Strip.sub (h : Strip G A D a b c d) : D ⊆ A := fun _ hi => (h.down hi).1

private lemma Strip.missing (h : Strip G A D a b c d) : c ∉ D := fun hi => (h.down hi).2.1 rfl

private lemma Strip.lift (h : Strip G A D a b c d) (hp : P ⊆ D) : fullPair c d P ⊆ A :=
  insert_subset h.right.1 (insert_subset h.left.1 (hp.trans h.sub))

private lemma Strip.lift_lt (h : Strip G A D a b c d) (hp : P ⊂ D) : fullPair c d P ⊂ A := by
  refine ⟨h.lift hp.1,?_⟩
  intro he
  apply hp.2
  intro i hi
  exact ((fullPair.mem.mp (he (h.sub hi))).resolve_left (h.down hi).2.2).resolve_left (h.down hi).2.1

private lemma Strip.run (h : Strip G A D a b c d) (r : Run G A a b) : Run G D c d := by
  refine ⟨h.ne,h.missing,h.rev.missing,?_⟩
  rw [h.mk_full]
  intro S hs hne z hz hz'
  obtain ⟨i,hi,j,hj,hj',hj'',he⟩ := r.out _ (hs.trans h.sub) hne _ (fullPair.sub hz) hz'
  have h₁ : j ≠ a := fun e => (h.down (hs hi)).2.1 ((h.left.2 _ (h.sub (hs hi))).mp (e ▸ he))
  have h₂ : j ≠ b := fun e => (h.down (hs hi)).2.2 ((h.right.2 _ (h.sub (hs hi))).mp (e ▸ he))
  exact ⟨i,hi,j,((fullPair.mem.mp hj).resolve_left h₂).resolve_left h₁,hj',hj'',he⟩

private lemma Strip.avoid (h : Strip G A D a b c d) (r : Run G A a b) (hx : OutsideLink G A a b) :
    OutsideLink G D c d := by
  obtain ⟨E,hE,ha,hb,hd,w,hw,he⟩ := hx
  refine ⟨insert c (insert b E),(hE.insert_vertex hw he).insert_vertex (mem_insert_of_mem ha)
    h.left.edge.symm,mem_insert_self _ _,?_,?_,b,mem_insert_of_mem (mem_insert_self _ _),
    h.right.edge.symm⟩
  · intro hi
    have hi' := (mem_insert.mp hi).resolve_left h.ne.symm
    exact (mem_insert.mp hi').elim (fun e => r.right (e ▸ h.right.1))
      (disjoint_right.mp hd h.right.1)
  exact disjoint_insert_left.mpr ⟨h.missing,disjoint_insert_left.mpr
    ⟨fun hi => r.right (h.sub hi),hd.mono_right h.sub⟩⟩

private lemma Strip.force {v w k l : V} (h : Strip G A D a b c d) (h' : Strip G A D v w k l)
    (hp : P ⊆ D) (hf : Visit G (fullPair c d P) A a b v w f) :
    FixedVisit G P D c d k l f := by
  have hc := h.left.force h'.left (fullPair.here c d P) hf.1 (fun i hi => (hf.2.2 _ hi).1)
  have hd := h.right.force h'.right (fullPair.there c d P) hf.1 (fun i hi => (hf.2.2 _ hi).2)
  refine build_visit ?_ hc hd hf.2.1
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [h'.inner]
  exact inner_iff.mpr ⟨hf.go (fullPair.sub hj),by rw [← hc]; exact f.injective.ne (h.down (hp hj)).2.1,
    by rw [← hd]; exact f.injective.ne (h.down (hp hj)).2.2⟩

private lemma Strip.return_visit {v w k l : V} (h : Strip G A D a b c d) (h' : Strip G A D v w k l)
    (hp : P ⊆ D) (he : G.Adj c d ↔ G.Adj k l) (hf : FixedVisit G P D c d k l f) :
    Visit G (fullPair c d P) A a b v w f := by
  have h₁ := (fixed_uses G _ _ _ _ _ _).into _ hf
  rw [h'.mk_full] at h₁
  exact ⟨h₁,hf.copy he,fun _ hi => ⟨h.left.pull h'.left (h.lift hp) h₁ hf.1.2 hi,
    h.right.pull h'.right (h.lift hp) h₁ hf.2 hi⟩⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

omit [Fintype V] in
private lemma Strip.test_up (h : Strip G A D a b c d) (r : Run G A a b) (hp : P ⊆ D)
    (hc : Linked G (fullPair c d P))
    (hi : ∀ i ∈ P, 2 ≤ (nbr G (fullPair c d P) i).card) :
    TestRun G (fullPair c d P) a b := by
  let S := fullPair c d P
  have h₁ : c ∈ S := fullPair.here ..
  have h₂ : d ∈ S := fullPair.there ..
  refine ⟨⟨hc,⟨_,h₁,h.left.edge⟩,_,h₂,h.right.edge⟩,?_⟩
  have edge (i j a) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (ha : a ∉ A) (he : G.Adj i a)
      {W : Finset V} (hs : S ⊆ W) (ha' : a ∈ W) : 2 ≤ (nbr G W i).card := by
    obtain ⟨v,hv,w,hw,_,hvw⟩ := hc.out (singleton_subset_iff.mpr hi) (mem_singleton_self _)
      hj (fun h => hne (mem_singleton.mp h).symm)
    exact at_least_two ha' (hs hw) (fun e => ha (e.symm ▸ h.lift hp hw)) he
      (mem_singleton.mp hv ▸ hvw)
  intro i h'
  rcases fullPair.mem.mp h' with e|e|h'
  · rw [e]
    exact edge _ _ _ h₂ h₁ h.ne.symm r.right h.right.edge fullPair.sub (fullPair.there ..)
  · rw [e]
    exact edge _ _ _ h₁ h₂ h.ne r.left h.left.edge fullPair.sub (fullPair.here ..)
  exact (hi _ h').trans (card_le_card (nbr_le _ _ fullPair.sub))

omit [Fintype V] in
private lemma Strip.enlarge (h : Strip G A D a b c d) (r : Run G A a b) (hp : P ⊆ D)
    (ht : TestRun G P c d) : TestRun G (fullPair c d P) a b := by
  obtain ⟨⟨hl,⟨i,hi,he⟩,j,hj,hj'⟩,hm⟩ := ht
  exact h.test_up r hp ((hl.insert_vertex hi he).insert_vertex (mem_insert_of_mem hj) hj') hm

private lemma Strip.count {v w k l : V} (h : Strip G A D a b c d) (h' : Strip G A D v w k l)
    (hp : P ⊆ D) (he : G.Adj c d ↔ G.Adj k l) :
    tally (Visit G (fullPair c d P) A a b v w) = tally (FixedVisit G P D c d k l) :=
  tally_equiv (Equiv.refl _) fun _ => ⟨h.force h' hp,h.return_visit h' hp he⟩

private lemma Strip.tests (h : Strip G A D a b c d) (r : Run G A a b) (ht : ProperTests G A a b) :
    ProperTests G D c d := by
  intro P hp hl
  have he := ht _ (h.lift_lt hp) (h.enlarge r hp.1 hl)
  unfold EqualVisits at he
  rw [h.count h hp.1 Iff.rfl,h.count h.rev hp.1 (G.adj_comm _ _)] at he
  exact (uses_visit G P D c d c d).unpin (uses_visit G P D c d d c)
    (fun hi => h.missing (hp.1 hi)) (fun hi => h.rev.missing (hp.1 hi)) h.ne
    h.missing h.rev.missing h.ne h.rev.missing h.missing h.ne.symm he

private lemma Strip.up (h : Strip G A D a b c d) (hf : Visit G D D c d d c f) :
    ∃ g, Visit G A A a b b a g := by
  have h₁ := uses_visit G D D c d d c
  obtain ⟨g,hg⟩ := (h₁.add c d).put (a := d) (b := c) (by simp [h.rev.missing,h.ne.symm])
    (by simp [h.missing,h.ne]) (h₁.put h.missing h.rev.missing ⟨f,hf⟩)
  have hv := h.return_visit h.rev (Finset.Subset.refl _) (G.adj_comm _ _) (f := g) hg
  rw [h.mk_full] at hv
  exact ⟨g,hv⟩

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private lemma Strip.free (h : Strip G A D a b c d) (r : Run G A a b)
    (hc : Credits G A a b) (hs : P ⊆ D) (hl : Lobe G P c) :
    ∃ f : V ≃ V, (insert c P).image f ⊆ A ∧ CopyPart G (insert c P) G f ∧ f c = d := by
  have h₁ : insert c P ⊆ A := insert_subset h.left.1 (hs.trans h.sub)
  obtain ⟨i,hi,he⟩ := hl.hits
  have hh : Lobe G (insert c P) a := by
    refine ⟨hl.conn.insert_vertex hi he,⟨_,mem_insert_self _ _,h.left.edge⟩,?_⟩
    intro j hj
    rcases mem_insert.mp hj with e|hj
    · rw [e]
      exact at_least_two (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem hi))
        (fun e => r.left (e.symm ▸ h.sub (hs hi))) h.left.edge he.symm
    exact (hl.high _ hj).trans (card_le_card (nbr_le _ _ (subset_insert _ _)))
  obtain ⟨f,hf,hf',he⟩ := hc _ h₁ hh
  exact ⟨_,hf,hf',h.left.force h.right (mem_insert_self _ _) hf he⟩

private lemma Strip.nbr_off (h : Strip G A D a b c d)
    (hn : ¬ G.Adj c d) : nbr G A c ⊆ nbr G D c := by
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [h.inner]
  exact mem_filter.mpr ⟨inner_iff.mpr ⟨hi,he.ne',fun e => hn (e ▸ he)⟩,he⟩

private lemma Strip.outer_high (h : Strip G A D a b c d) (r : Run G A a b)
    (hc : Credits G A a b) (hl : Linked G D)
    (ht : 2 ≤ (nbr G D c).card) : 2 ≤ (nbr G A d).card := by
  obtain ⟨P,hp,hP,hh⟩ := two_paths hl h.missing ht
  obtain ⟨f,hf,hf',he⟩ := h.free r hc hp hP
  have eq := hf'.image.degree (mem_insert_self c P)
  rw [he] at eq
  exact hh.trans ((card_le_card (nbr_le _ _ (subset_insert _ _))).trans
    (eq.le.trans (card_le_card (nbr_le _ _ hf))))

private lemma Strip.free_credit (h : Strip G A D a b c d) (r : Run G A a b)
    (hc : Credits G A a b) (ht : (nbr G A c).card ≤ 1) : Credits G D c d := by
  intro P hp hl
  obtain ⟨f,hf,hf',he⟩ := h.free r hc hp hl
  refine ⟨f,?_,fun _ hi _ hj => hf' _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj),
    fun _ hi => he ▸ hf' _ (mem_insert_of_mem hi) _ (mem_insert_self _ _)⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [h.inner]
  have hj' : j ∈ insert c P := mem_insert_of_mem hj
  refine inner_iff.mpr ⟨hf (mem_image_of_mem _ hj'),?_,fun e =>
    (h.down (hp hj)).2.1 (f.injective (e.trans he.symm))⟩
  intro hfc
  have eq := hf'.image.degree hj'
  rw [hfc] at eq
  exact (show ¬ (2 : ℕ) ≤ 1 by decide) ((hl.high _ hj).trans
    (eq.le.trans ((card_le_card (nbr_le _ _ hf)).trans ht)))

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private lemma Strip.out_degree (h : Strip G A D a b c d) (he : G.Adj c d) :
    (nbr G A c).card = (nbr G D c).card + 1 := by
  have ht : nbr G A c = insert d (nbr G D c) := by
    ext i
    rw [h.inner]
    simp only [nbr,mem_filter,mem_insert,inner_iff]
    constructor
    · rintro ⟨hi,hi'⟩
      by_cases e : i = d
      · exact .inl e
      exact .inr ⟨⟨hi,hi'.ne',e⟩,hi'⟩
    rintro (e|hi)
    · rw [e]; exact ⟨h.right.1,he⟩
    exact ⟨hi.1.1,hi.2⟩
  rw [ht,card_insert_of_notMem (show d ∉ nbr G D c from fun h' => h.rev.missing (mem_filter.mp h').1)]

private lemma Strip.chord_move (h : Strip G A D a b c d) (r : Run G A a b) (hw : D.Nonempty)
    (hl : Linked G A) (he : G.Adj c d) (hc : Credits G A a b) :
    ∃ f, Moves G A G A f ∧ f c = d := by
  have ht : Thick G A := by
    have h₁ := (h.run r).left_door hw
    have h₂ := (h.run r).rev.left_door hw
    intro i hi
    by_cases e : i = c
    · rw [e]
      obtain ⟨j,hj,he'⟩ := h₁
      exact at_least_two (h.sub hj) h.right.1 (h.down hj).2.2 he'.symm he
    by_cases e' : i = d
    · rw [e']
      obtain ⟨j,hj,he'⟩ := h₂
      exact at_least_two (h.sub hj) h.left.1 (h.down hj).2.1 he'.symm he.symm
    have hi' : i ∈ D := by rw [h.inner]; exact inner_iff.mpr ⟨hi,e,e'⟩
    have hh := (h.run r).degree hi'
    rwa [h.mk_full] at hh
  have hl' : Lobe G A a :=
    ⟨hl,⟨_,h.left.1,h.left.edge⟩,
      fun i hi => (ht _ hi).trans (card_le_card (nbr_le _ _ (subset_insert _ _)))⟩
  obtain ⟨f,hf,hf',he⟩ := hc _ (Finset.Subset.refl _) hl'
  have hi : A.image f = A :=
    eq_of_subset_of_card_le hf (card_image_of_injective _ f.injective).ge
  exact ⟨f,⟨mem_stable hi,hf'⟩,h.left.force h.right h.left.1 hf he⟩

private lemma Strip.less (h : Strip G A D a b c d) (hf : Moves G A G A f)
    (hc : f c = d) (hd : f d ≠ c) (ht : (nbr G D d).card ≤ 1)
    (hp : P ⊆ D) (hl : Lobe G P c) : P ⊂ D := by
  refine ⟨hp,?_⟩
  intro hall
  have hi : f d ∈ P := hall (by
    rw [h.inner]
    exact inner_iff.mpr ⟨(hf.mem _).mp h.right.1,hd,
      fun e => h.ne (f.injective (hc.trans e.symm))⟩)
  obtain ⟨i,hi',j,hj',hne⟩ := one_lt_card.mp (hl.high _ hi)
  have h₁ (v) (hv : v ∈ nbr G (insert c P) (f d)) : f.symm v ∈ nbr G D d := by
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    have hv' : v ∈ A := (insert_subset h.left.1 (hp.trans h.sub)) hv
    have hneq : v ≠ d := (mem_insert.mp hv).elim (fun e => e.symm ▸ h.ne)
      (fun hh => (h.down (hp hh)).2.2)
    rw [h.inner]
    have adj := (hf.inverse.adj _ ((hf.mem _).mp h.right.1) _ hv').mp he
    rw [f.symm_apply_apply] at adj
    exact mem_filter.mpr ⟨inner_iff.mpr ⟨(hf.inverse.mem _).mp hv',
      fun e => hneq ((f.symm_apply_eq.mp e).trans hc),adj.ne'⟩,adj⟩
  exact hne (f.symm.injective (card_le_one_iff.mp ht (h₁ _ hi') (h₁ _ hj')))

variable [Fintype V]

private lemma Strip.chord_credit (h : Strip G A D a b c d) (r : Run G A a b) (he : G.Adj c d)
    (hT : ProperTests G A a b) (hf : Moves G A G A f) (hc : f c = d)
    (hd : f d ≠ c) (ht : (nbr G D d).card ≤ 1) : Credits G D c d := by
  intro P hp hl
  have hs := h.less hf hc hd ht hp hl
  have ht' : TestRun G (fullPair c d P) a b := by
    obtain ⟨i,hi,hic⟩ := hl.hits
    exact h.test_up r hp ((hl.conn.insert_vertex hi hic).insert_vertex (mem_insert_self _ _) he)
      (fun _ hi => (hl.high _ hi).trans (card_le_card (nbr_le _ _ (subset_insert _ _))))
  obtain ⟨g,hg⟩ := (hT _ (h.lift_lt hs) ht').flip (h.lift hp)
  have hh := (h.force h.rev hp hg).1.1
  exact ⟨g,hh.1,hh.2.1,fun i hi => (hh.2.2 _ hi).1⟩

private lemma Strip.advance (h : Strip G A D a b c d) (r : Run G A a b)
    (hT : ProperTests G A a b) (hc : Fair G A a b)
    (hl : Linked G A) (hl' : Linked G D) (hw : D.Nonempty) :
    (∃ f, Visit G A A a b b a f) ∨ Fair G D c d ∨
      (2 ≤ (nbr G D c).card ∧ 2 ≤ (nbr G D d).card) := by
  by_cases he : G.Adj c d
  · obtain ⟨f,hf,hf'⟩ := h.chord_move r hw hl he hc.1
    by_cases hd : f d = c
    · exact .inl ⟨_,h.left.undo h.right hf hf' hd⟩
    have hh := hf.degree h.left.1
    rw [hf',h.out_degree he,h.rev.out_degree he.symm] at hh
    by_cases hhigh : 2 ≤ (nbr G D c).card
    · exact .inr (.inr ⟨hhigh,by omega⟩)
    exact .inr (.inl ⟨h.chord_credit r he hT hf hf' hd (by omega),
      h.rev.chord_credit r.rev he.symm hT.rev hf.inverse
        (f.symm_apply_eq.mpr hf'.symm) (fun e => hd (f.symm_apply_eq.mp e).symm) (by omega)⟩)
  have he' : ¬ G.Adj d c := fun h => he h.symm
  have h₁ := card_le_card (h.nbr_off he)
  have h₂ := card_le_card (h.rev.nbr_off he')
  have h₃ := h.outer_high r hc.1 hl'
  have h₄ := h.rev.outer_high r.rev hc.2 hl'
  by_cases hhigh : 2 ≤ (nbr G D c).card
  · exact .inr (.inr ⟨hhigh,(h₃ hhigh).trans h₂⟩)
  have hhigh' : ¬ 2 ≤ (nbr G D d).card := fun h => hhigh ((h₄ h).trans h₁)
  exact .inr (.inl ⟨h.free_credit r hc.1 (by omega),h.rev.free_credit r.rev hc.2 (by omega)⟩)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

/-- Reversal of a two-terminal network. Each proper connected interior test
has equal forward and reverse counts. Single-ended probes can also move
between the endpoints. The external connection excludes a crossing. -/
private lemma Run.reverse (h : Run G A a b) (hm : ¬ HasK4Minor G) (hx : OutsideLink G A a b)
    (ht : ProperTests G A a b) (hc : Fair G A a b) :
    ∃ f, Visit G A A a b b a f := by
  induction A using Finset.strongInductionOn generalizing a b with
  | _ A ih =>
    by_cases hw : A.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hw]
      exact ⟨Equiv.refl V,by simp [Visit,CopyPart]⟩
    by_cases hl : Linked G A
    swap
    · exact ht.disconnected h hl
    by_cases ha : 2 ≤ (nbr G A a).card
    · exact h.reverse_high hm hx hw hl ht ha (hc.1.high hl h.left ha)
    have hb : ¬ 2 ≤ (nbr G A b).card := fun h' => ha (hc.2.high hl h.right h')
    obtain ⟨c,hc'⟩ := sole_of_one (h.left_door hw) (by omega)
    obtain ⟨d,hd'⟩ := sole_of_one (h.rev.left_door hw) (by omega)
    by_cases he : c = d
    · subst d
      exact ⟨_,hc'.undo hd' (reflexive _ _) rfl rfl⟩
    let D := innerPair A c d
    have hs : Strip G A D a b c d := ⟨hc',hd',he,rfl⟩
    have hr := hs.run h
    have hT := hs.tests h ht
    have hd := hs.avoid h hx
    have hlt : D ⊂ A := ⟨hs.sub,fun hh => hs.missing (hh hc'.1)⟩
    by_cases hw' : D.Nonempty
    swap
    · have h₁ : Fair G D c d := by
        have aux (c d : V) : Credits G D c d := by
          intro P hp hP
          obtain ⟨i,hi,_⟩ := hP.hits
          exact (hw' ⟨i,hp hi⟩).elim
        exact ⟨aux _ _,aux _ _⟩
      obtain ⟨f,hf⟩ := ih _ hlt hr hd hT h₁
      exact hs.up hf
    by_cases hl' : Linked G D
    swap
    · obtain ⟨f,hf⟩ := hT.disconnected hr hl'
      exact hs.up hf
    rcases hs.advance h ht hc hl hl' hw' with hv|hv|⟨hv,hw⟩
    · exact hv
    · obtain ⟨f,hf⟩ := ih _ hlt hr hd hT hv
      exact hs.up hf
    obtain ⟨f,hf⟩ := hr.reverse_high hm hd hw' hl' hT hv hw
    exact hs.up hf

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private lemma PairRoot.run (h : PairRoot G u x a b) (hp : Piece G A (shell G x)ᶜ)
    (hc : ∀ v ≠ u, Linked G ((univ.erase u).erase v)) : Run G A a b := by
  have ho (i) (hi : i ∈ shell G x) : i ∉ A := fun h => mem_compl.mp (hp.1 h) hi
  have hu : u ∉ fullPair a b A := fun h' => ((fullPair.mem.mp h').resolve_left
    (pins_mem.mp h.rev.left).1.symm).elim (pins_mem.mp h.left).1.symm (ho _ h.leaf.shell)
  have hx : x ∉ fullPair a b A := fun h' => ((fullPair.mem.mp h').resolve_left
    h.rev.edge.ne).elim h.edge.ne (ho _ (shell_center _ _))
  refine ⟨h.ne,ho _ h.in_shell,ho _ h.rev.in_shell,?_⟩
  rintro S hs ⟨w,hw⟩ z hz hz'
  have ht : S ⊆ (univ.erase u).erase z := fun i hi => mem_erase.mpr ⟨fun e => hz' (e ▸ hi),
    mem_erase.mpr ⟨fun e => ho _ h.leaf.shell (e ▸ hs hi),mem_univ _⟩⟩
  have hx' : x ∈ (univ.erase u).erase z := mem_erase.mpr ⟨fun e => hx (e.symm ▸ hz),
    mem_erase.mpr ⟨h.leaf.ne.symm,mem_univ _⟩⟩
  obtain ⟨i,hi,j,hj,hj',he⟩ := (hc _ (fun e => hu (e ▸ hz))).out ht hw hx'
    (fun ht => ho _ (shell_center _ _) (hs ht))
  refine ⟨i,hi,j,?_,hj',(mem_erase.mp hj).1,he⟩
  rcases mem_union.mp (hp.adj_shell (hs hi) he) with hj₁|hj₁
  · rcases h.shell_cases hj₁ with e|e|e|e
    · exact (mem_compl.mp (hp.1 (hs hi)) (shell_mem.mpr (.inr (e ▸ he.symm)))).elim
    · exact ((mem_erase.mp (mem_erase.mp hj).2).1 e).elim
    · rw [e]; exact fullPair.here ..
    rw [e]; exact fullPair.there ..
  exact fullPair.sub hj₁

private lemma PairRoot.outside (h : PairRoot G u x a b) (hp : A ⊆ (shell G x)ᶜ) :
    OutsideLink G A a b := by
  have ho (i) (hi : i ∈ shell G x) : i ∉ A := fun h => mem_compl.mp (hp h) hi
  exact ⟨{a,x},linked_pair h.edge.symm,mem_insert_self _ _,by simp [h.ne.symm,h.rev.edge.ne'],
    disjoint_insert_left.mpr ⟨ho _ h.in_shell,disjoint_singleton_left.mpr (ho _ (shell_center _ _))⟩,
    x,mem_insert_of_mem (mem_singleton_self _),h.rev.edge⟩

private lemma Aligned.balanced_flip (hd : Aligned G H σ U u x) (r : PairRoot G u x a b)
    (hm : ¬ HasK4Minor G) (hc : ∀ v ≠ u, Linked G ((univ.erase u).erase v))
    (hp : Piece G A (shell G x)ᶜ) (ha : A.Nonempty)
    (hb : ((shell G x)ᶜ \ A).Nonempty) (ht : BalancedAt G u x a b A) :
    Nonempty (G ≃g H) := by
  by_contra hn
  have he : (shell G x)ᶜ \ ((shell G x)ᶜ \ A) = A := by
    ext i
    simp only [mem_sdiff]
    have hh : i ∈ A → i ∈ (shell G x)ᶜ := fun hi => hp.1 hi
    tauto
  have hB := r.each hp.inverse hb (by rwa [he]) (hd.at_most_two r.degree hn) hc
  have htes := hd.tests hp r hB hn
  obtain ⟨k,hk⟩ := (r.run hp hc).reverse hm (r.outside hp.1) htes (ht.fair r hp.1)
  obtain ⟨t,f,g,h⟩ := hd.frame hp ha hb
  have hx := h.right.compose h.left.inverse
  obtain ⟨i,hi,hne⟩ := h.differ hp hd hn
  apply hd.no_flex hp ha hb hn
  exact r.free hp.1 hx ⟨i,hi,fun h => hne ((congrArg f h).trans (f.apply_symm_apply _))⟩
    ⟨mem_stable (hk.done rfl),hk.2.1⟩ (fun _ hi => (hk.2.2 _ hi).1) (fun _ hi => (hk.2.2 _ hi).2)

private lemma Aligned.remains (hd : Aligned G H σ U u x) (hm : ¬ HasK4Minor G)
    (hc : ∀ v ≠ u, Linked G ((univ.erase u).erase v)) (ht : (G.neighborSet x).ncard = 3)
    (hn : ¬ Nonempty (G ≃g H)) : Linked G (shell G x)ᶜ := by
  obtain ⟨a,b,hab,hp⟩ := card_eq_two.mp (hd.leaf.pins_card ht)
  have r : PairRoot G u x a b := ⟨hd.leaf,hab,hp⟩
  intro P i hi hp hstep j hj
  obtain ⟨A,hi',hl,hA⟩ := component_at G hi
  by_cases h' : j ∈ A
  · exact hl P i hi' hp (fun _ hi _ hj => hstep _ (hA.1 hi) _ (hA.1 hj)) j h'
  have ha : A.Nonempty := ⟨_,hi'⟩
  have hb : ((shell G x)ᶜ \ A).Nonempty := ⟨j,mem_sdiff.mpr ⟨hj,h'⟩⟩
  rcases hd.balances hA ha hb r hn with hx|hx
  · exact (hn (hd.balanced_flip r hm hc hA ha hb hx)).elim
  have hh : ((shell G x)ᶜ \ ((shell G x)ᶜ \ A)).Nonempty :=
    ⟨i,mem_sdiff.mpr ⟨hi,fun h => (mem_sdiff.mp h).2 hi'⟩⟩
  exact (hn (hd.balanced_flip r hm hc hA.inverse hb hh hx)).elim

/-- A unique leaf on a degree-three support in a graph with a
two-connected core. It suffices that removing the closed neighborhood
of the support disconnects the graph. -/
theorem two_channel_reconstruction (hn : 5 ≤ Fintype.card V)
    (hd : SameDeck G H) (hm : ¬ HasK4Minor G)
    (hu : (G.neighborSet u).ncard = 1) (hx : G.Adj u x)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (ht : (G.neighborSet x).ncard = 3)
    (hc : ∀ v ≠ u, (G.induce {i | i ≠ u ∧ i ≠ v}).Connected)
    (hs : ¬ (G.induce {i | i ≠ x ∧ ¬ G.Adj x i}).Connected) :
    Nonempty (G ≃g H) := by
  obtain ⟨_,h⟩ := match_deck (by omega) hd
  obtain ⟨z,hz⟩ := exists_parent hu
  have he := (hz x).mp hx
  subst z
  obtain ⟨_,_,⟨e⟩,ha⟩ := h.pin_support hz hmin
  by_contra hno
  have hc' (v) (hv : v ≠ u) : Linked G ((univ.erase u).erase v) := by
    apply connected_linked
    have h₁ := hc v hv
    rwa [outside_connected] at h₁
  have h' := ha.remains hm hc' ht (fun ⟨f⟩ => hno ⟨f.trans e⟩)
  have hcard : (shell G x).card = 4 := by
    rw [shell,card_insert_of_notMem (by simp [nbr]),nbr_all,ht]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (shell G x)ᶜ.card by rw [card_compl]; omega)
  have he : {i | i ≠ x ∧ ¬ G.Adj x i} = (↑(shell G x)ᶜ : Set V) := by
    ext i
    simp [shell_mem]
  rw [he] at hs
  exact hs (h'.connected hi)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private def seenOn (P : Finset V) (f : V ≃ V) (i : V) := if i ∈ P then f i else i

omit [Fintype V] in
private lemma seenOn.eq (P : Finset V) (f g : V ≃ V) :
    seenOn P f = seenOn P g ↔ ∀ i ∈ P, f i = g i := by
  refine ⟨fun h i hi => by simpa [seenOn,hi] using congrFun h i,fun h => ?_⟩
  ext i
  by_cases hi : i ∈ P
  · simp [seenOn,hi,h i hi]
  simp [seenOn,hi]

private def fiberSum (P : Finset V) (M : (V ≃ V) → Prop) (f : V ≃ V) :=
  tally (fun g => M g ∧ ∀ i ∈ P, g i = f i)

private lemma match_fibers {M N R S : (V ≃ V) → Prop} (ht : ∀ f, M f → R f) (hu : ∀ f, N f → S f)
    (hn : ∃ f, R f) (he : tally R = tally S)
    (hm : ∀ f g, R f → S g → fiberSum P R f = fiberSum P S g ∧
      fiberSum P M f = fiberSum P N g) :
    tally M = tally N := by
  have hp : 0 < tally R := by
    obtain ⟨f,hf⟩ := hn
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨f,mem_univ _,?_⟩
    rw [if_pos hf]; decide
  apply Nat.eq_of_mul_eq_mul_right hp
  conv => lhs; rw [he]
  let D (A : (V ≃ V) → Prop) (F : V → V) := tally (fun f => A f ∧ seenOn P f = F)
  have h₁ (A) : tally A = ∑ F, D A F := (tally_fiber A (seenOn P)).symm
  have h₂ (A : (V ≃ V) → Prop) (f) : D A (seenOn P f) = fiberSum P A f := by
    simp only [D,fiberSum,seenOn.eq]
  have h₃ (A B : (V ≃ V) → Prop) (hab : ∀ f, A f → B f) (F)
      (he : D B F = 0) : D A F = 0 := by
    by_contra! hz
    obtain ⟨f,hf,hf'⟩ := count_pos (Nat.pos_of_ne_zero hz)
    have h₄ : 0 < D B F := by
      refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨f,mem_univ _,?_⟩
      rw [if_pos ⟨hab _ hf,hf'⟩]; decide
    omega
  rw [h₁ M,h₁ N,h₁ R,h₁ S,mul_comm (∑ F, D N F),sum_mul,sum_mul]
  refine sum_congr rfl fun F _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun L _ => ?_
  by_cases hF : D R F = 0
  · rw [hF,h₃ M R ht F hF,zero_mul,zero_mul]
  by_cases hL : D S L = 0
  · rw [hL,h₃ N S hu L hL,mul_zero,mul_zero]
  obtain ⟨f,hf,rfl⟩ := count_pos (Nat.pos_of_ne_zero hF)
  obtain ⟨g,hg,rfl⟩ := count_pos (Nat.pos_of_ne_zero hL)
  obtain ⟨hr,hm⟩ := hm _ _ hf hg
  rw [h₂,h₂,h₂,h₂,hr,hm,mul_comm]

private lemma fiberSum.transport {M N : (V ≃ V) → Prop}
    (he : ∀ i ∈ P, e (f i) = g i)
    (hm : ∀ k : V ≃ V, (∀ i ∈ P, k i = f i) → (M k ↔ N (k.trans e))) :
    fiberSum P M f = fiberSum P N g := by
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun k => k.trans e,fun k => k.trans e.symm,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro k
  have hh : (∀ i ∈ P, E k i = g i) ↔ (∀ i ∈ P, k i = f i) :=
    ⟨fun h _ hi => e.injective ((h _ hi).trans (he _ hi).symm),
      fun h i hi => (congrArg e (h i hi)).trans (he i hi)⟩
  rw [hh]
  exact ⟨fun h => ⟨(hm _ h.2).mp h.1,h.2⟩,fun h => ⟨(hm _ h.2).mpr h.1,h.2⟩⟩

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

private lemma Moves.grow (hf : Moves G P H Q f) (ha : a ∉ P) (hc : c ∉ Q)
    (h : ∀ i ∈ P, G.Adj a i ↔ H.Adj c (f i)) :
    ∃ e, Moves G (insert a P) H (insert c Q) e ∧ e a = c ∧ ∀ i ∈ P, e i = f i := by
  let e := f.trans (Equiv.swap (f a) c)
  have he : e a = c := Equiv.swap_apply_left _ _
  have ht (i) (hi : i ∈ P) : e i = f i :=
    Equiv.swap_apply_of_ne_of_ne (f.injective.ne (fun hh => ha (hh ▸ hi)))
      (fun hh => hc (hh ▸ (hf.mem _).mp hi))
  have hi : (insert a P).image e = insert c Q := by
    rw [image_insert,he,show P.image e = P.image f from image_congr ht,hf.image]
  refine ⟨e,⟨fun i => by rw [← hi,image_test],?_⟩,he,ht⟩
  intro i hi j hj
  rcases mem_insert.mp hi with h₁|h₁ <;> rcases mem_insert.mp hj with h₂|h₂
  · simp [h₁,h₂]
  · rw [h₁,he,ht _ h₂]; exact h _ h₂
  · rw [h₂,he,ht _ h₁,G.adj_comm,H.adj_comm]; exact h _ h₁
  rw [ht _ h₁,ht _ h₂]; exact hf.adj _ h₁ _ h₂

private lemma MinimalLink.tail (h : MinimalLink G P a b) (hab : a ≠ b) :
    ∃ i, MinimalLink G (P.erase a) i b ∧ ∀ j ∈ P.erase a, G.Adj a j ↔ j = i := by
  have hd := (show MinimalLink G P b a from ⟨h.1,h.2.2.1,h.2.1,
    fun S hs hb ha => h.2.2.2 S hs ha hb⟩).tip_degree
  obtain ⟨k,hk,i,hi,_,he⟩ := h.1.out (singleton_subset_iff.mpr h.2.1)
    (mem_singleton_self _) h.2.2.1 (fun he => hab (mem_singleton.mp he).symm)
  rw [mem_singleton.mp hk] at he
  refine ⟨i,⟨h.1.shave h.2.1 hd h.2.2.1 hab,mem_erase.mpr ⟨he.ne',hi⟩,
    mem_erase.mpr ⟨hab.symm,h.2.2.1⟩,?_⟩,?_⟩
  · intro S hs hi hb hl
    refine h.2.2.2 _ ⟨insert_subset h.2.1 (hs.1.trans (erase_subset _ _)),?_⟩
      (mem_insert_self _ _) (mem_insert_of_mem hb) (hl.insert_vertex hi he.symm)
    exact fun h' => hs.2 fun v hv =>
      (mem_insert.mp (h' (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
  intro j hj
  exact ⟨fun he' => card_le_one_iff.mp hd (mem_filter.mpr ⟨(mem_erase.mp hj).2,he'⟩)
    (mem_filter.mpr ⟨hi,he⟩),fun h => h.symm ▸ he⟩

private lemma MinimalLink.eq_one (h : MinimalLink G P a b) : a = b ↔ P.card = 1 := by
  constructor
  · intro he
    have ht := singleton_subset_iff.mpr h.2.1
    have hh := Finset.Subset.antisymm ht (show P ⊆ {a} by
      by_contra hn
      exact h.2.2.2 _ ⟨ht,hn⟩ (mem_singleton_self _) (mem_singleton.mpr he.symm) (linked_one G a))
    rw [← hh,card_singleton]
  intro hc
  exact card_le_one_iff.mp hc.le h.2.1 h.2.2.1

private lemma MinimalLink.equate (h : MinimalLink G P a b) (k : MinimalLink H Q c d)
    (he : P.card = Q.card) : ∃ f, Moves G P H Q f ∧ f a = c ∧ f b = d := by
  induction P using Finset.strongInductionOn generalizing Q a c with
  | _ P ih =>
    by_cases hab : a = b
    · have hp := h.eq_one.mp hab
      have hq := he.symm.trans hp
      have hcd := k.eq_one.mpr hq
      have hp' : P = {a} := eq_of_subset_of_card_le
        (fun _ hi => mem_singleton.mpr (card_le_one_iff.mp hp.le hi h.2.1)) (by simp [hp])
      have hq' : Q = {c} := eq_of_subset_of_card_le
        (fun _ hi => mem_singleton.mpr (card_le_one_iff.mp hq.le hi k.2.1)) (by simp [hq])
      rw [hp',hq',← hab,← hcd]
      refine ⟨Equiv.swap a c,⟨?_,?_⟩,Equiv.swap_apply_left _ _,Equiv.swap_apply_left _ _⟩
      · intro i
        rw [mem_singleton,mem_singleton]
        exact ⟨fun h => by rw [h,Equiv.swap_apply_left],fun h =>
          (Equiv.swap a c).injective (h.trans (Equiv.swap_apply_left _ _).symm)⟩
      intro i hi j hj
      simp [mem_singleton.mp hi,mem_singleton.mp hj]
    have hcd : c ≠ d := fun hh => hab (h.eq_one.mpr (he.trans (k.eq_one.mp hh)))
    obtain ⟨i,hi,hi'⟩ := h.tail hab
    obtain ⟨j,hj,hj'⟩ := k.tail hcd
    obtain ⟨f,hf,hfi,hfb⟩ := ih _ (erase_ssubset h.2.1) hi hj
      (by rw [card_erase_of_mem h.2.1,card_erase_of_mem k.2.1,he])
    obtain ⟨e,he,hea,he'⟩ := hf.grow (notMem_erase _ _) (notMem_erase _ _) (by
      intro v hv
      rw [hi' _ hv,hj' _ ((hf.mem _).mp hv),← hfi]
      exact f.injective.eq_iff.symm)
    rw [insert_erase h.2.1,insert_erase k.2.1] at he
    exact ⟨e,he,hea,(he' _ hi.2.2.1).trans hfb⟩

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {X Y : Finset V} {v : V}

private def CleanRun (G : SimpleGraph V) (U : Finset V) (a b : V) :=
  ∀ z ∈ U, z ≠ a → z ≠ b → ∀ P, Piece G P (U.erase z) → P.Nonempty → a ∈ P ∨ b ∈ P

private lemma CleanRun.rev (h : CleanRun G U a b) : CleanRun G U b a :=
  fun _ hz hb ha _ hp hne => (h _ hz ha hb _ hp hne).symm

private lemma Divide.start_side (h : Divide G U L R a b z) (hc : CleanRun G U a b) :
    Linked G L :=
  h.left_link (hc _ h.mid h.at_left.2.symm h.rev.at_left.2.symm)

private lemma Divide.in_left (h : Divide G U L R a b z) : L ⊆ U :=
  h.left.1.trans (erase_subset _ _)

private lemma Divide.away (h : Divide G U L R a b z) : z ∉ L :=
  fun hz => (mem_erase.mp (h.left.1 hz)).1 rfl

private lemma Divide.before (h : Divide G U L R a b z) (k : Divide G U X Y a b w)
    (hc : CleanRun G U a b) (hu : Linked G U) (hw : w ∈ R) : L ⊂ X ∧ z ∈ X := by
  have hm : L ⊆ U.erase w := fun i hi =>
    mem_erase.mpr ⟨fun e => disjoint_right.mp h.sep hw (e ▸ hi),h.in_left hi⟩
  have hs := (h.start_side hc).within k.left hm h.start k.start
  obtain ⟨i,hi,j,hj,hj',he⟩ := hu.out h.in_left h.start h.mid h.away
  have hjz : j = z := by
    by_contra hn
    exact hj' (h.left.2 _ hi _ (mem_erase.mpr ⟨hn,hj⟩) he)
  have hz : z ∈ X := k.left.2 _ (hs hi) _ (mem_erase.mpr
    ⟨fun e => h.rev.away (e.symm ▸ hw),h.mid⟩) (hjz ▸ he)
  exact ⟨⟨hs,fun he => h.away (he hz)⟩,hz⟩

private structure FirstCut (G : SimpleGraph V) (U L R : Finset V) (a b z : V) : Prop extends
    Divide G U L R a b z where
  conn : Linked G L
  front : ∀ i ∈ L, Between G U i a b → i = a

private lemma first_exists (h : Divide G U L R a b z) (hc : CleanRun G U a b) (hu : Linked G U) :
    ∃ L R z, FirstCut G U L R a b z := by
  let S := U.powerset.filter fun P => ∃ Q w, Divide G U P Q a b w
  have hh {P Q w} (h : Divide G U P Q a b w) : P ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr h.in_left,_,_,h⟩
  obtain ⟨A,hA,hm⟩ := exists_min_image S Finset.card ⟨_,hh h⟩
  obtain ⟨B,v,k⟩ := (mem_filter.mp hA).2
  refine ⟨A,B,v,k,k.start_side hc,?_⟩
  intro i hi he
  by_contra hne
  obtain ⟨X,Y,p⟩ := he.split (k.in_left hi) k.at_left.1 k.rev.at_left.1 (Ne.symm hne)
    (fun e => k.not_left (e.symm ▸ hi))
  have hz := (k.rev.before p.rev hc.rev hu hi).2
  exact (card_lt_card (p.before k hc hu hz).1).not_ge (hm _ (hh p))

private lemma FirstCut.contains (h : FirstCut G U L R a b z) (p : Route G U P a b)
    (k : Divide H T X Y c d w) (hf : Passage G (P ∪ L) H T a b c d f) : L.image f ⊆ X := by
  have h₁ : f.symm w ∉ L := by
    intro hi
    have he : Between G (P ∪ L) (f.symm w) a b := fun _ hs hl => hf.via k.pass hs hl
    have hv := h.front _ hi (h.toDivide.extend_left p he hi)
    exact k.at_left.2 (hf.left.symm.trans (f.symm_apply_eq.mp hv).symm)
  have hsub : L.image f ⊆ T.erase w := by
    intro i hi
    refine mem_erase.mpr ⟨?_,hf.into subset_union_right hi⟩
    exact fun e => h₁ ((image_test f _ _).mp (by rw [f.apply_symm_apply]; exact e ▸ hi))
  exact (hf.along subset_union_right h.conn).within k.left hsub
    (hf.left ▸ mem_image_of_mem _ h.start) k.start

private lemma FirstCut.full (h : FirstCut G U L R a b z) (p : Route G U P a b)
    (k : Divide H T X Y c d w) (hf : Passage G (P ∪ L) H T a b c d f) (hc : X.card ≤ L.card) :
    L.image f = X ∧ f z = w := by
  have h₁ := eq_of_subset_of_card_le (h.contains p k hf)
    (by rw [card_image_of_injective _ f.injective]; exact hc)
  have hz := h.toDivide.pass _ p.sub p.path.1 p.safe.1 p.safe.2.1
  have ht := p.path.1.join_at h.conn p.safe.1 h.start
  obtain ⟨i,hi,j,hj,hj',he⟩ := ht.out subset_union_right h.start
    (mem_union_left _ hz) h.toDivide.away
  have hjz : j = z := by
    by_contra hn
    exact hj' (h.left.2 _ hi _ (mem_erase.mpr ⟨hn,(union_subset p.sub h.toDivide.in_left) hj⟩) he)
  refine ⟨h₁,?_⟩
  have hfi : f i ∈ X := h₁ ▸ mem_image_of_mem f hi
  by_contra hn
  have hfj := k.left.2 _ hfi _ (mem_erase.mpr
    ⟨by rwa [hjz],hf.sub _ hj⟩) ((hf.copy _ (mem_union_right _ hi) _ hj).mp he)
  rw [← h₁,image_test] at hfj
  exact hj' hfj

private lemma FirstCut.before_last (h : FirstCut G U L R a b z) (k : Divide G U X Y b a w)
    (hc : CleanRun G U a b) : L ⊆ Y := by
  have hw : w ∉ L := fun hi => k.rev.at_left.2 (h.front _ hi k.rev.pass).symm
  have h₁ : L ⊆ U.erase w := fun _ hi => mem_erase.mpr
    ⟨fun e => hw (e ▸ hi),h.toDivide.in_left hi⟩
  exact (h.toDivide.start_side hc).within k.right h₁ h.start k.finish

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {K : SimpleGraph V} {k l v : V} {X Y : Finset V} {e t : V ≃ V}

private lemma Route.clean (p : Route G U P a b) : CleanRun G P a b := by
  intro z hz _ _ S hs hne
  by_contra! hh
  have ht : P \ S ⊂ P := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (mem_erase.mp (hs.1 hi)).2)).2 hi⟩
  exact p.path.2.2.2 _ ht (mem_sdiff.mpr ⟨p.safe.1,hh.1⟩) (mem_sdiff.mpr ⟨p.safe.2.1,hh.2⟩)
    (p.path.1.remainder hz hs)

private lemma Divide.travel (h : Divide H T L R c d z) (_p : Route G U P a b)
    (hf : Passage G P H T a b c d f) (he : f v = z)
    (hs : S ⊆ P.erase v) (hl : Linked G S) (hi : i ∈ S) (hi' : f i ∈ L) :
    S.image f ⊆ L := by
  have hs' := hs.trans (erase_subset _ _)
  refine (hf.along hs' hl).within h.left ?_ (mem_image_of_mem _ hi) hi'
  intro j hj
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  exact mem_erase.mpr ⟨by rw [← he]; exact f.injective.ne (mem_erase.mp (hs hm)).1,
    hf.sub _ (hs' hm)⟩

private lemma Route.agree_side (p : Route G U P a b) (h : Divide H T L R c d z)
    (q : Divide K S X Y k l w) (hf : Passage G P H T a b c d f)
    (hg : Passage G P K S a b k l g) (hv : v ∈ P) (hfv : f v = z) (hgv : g v = w)
    (hi : i ∈ P) (hi' : f i ∈ L) : g i ∈ X := by
  obtain ⟨A,hiA,hA,ha⟩ := component_at G (mem_erase.mpr
    ⟨show i ≠ v from fun e => h.away ((congrArg f e).trans hfv ▸ hi'),hi⟩)
  have left := h.travel p hf hfv ha.1 hA hiA hi'
  have hx : a ∈ A := by
    refine (p.clean _ hv (fun e => h.at_left.2 (hf.left.symm.trans
      ((congrArg f e.symm).trans hfv))) (fun e => h.rev.at_left.2 (hf.right.symm.trans
      ((congrArg f e.symm).trans hfv))) _ ha ⟨i,hiA⟩).resolve_right ?_
    exact fun hb => h.not_left (hf.right ▸ left (mem_image_of_mem f hb))
  exact q.travel p hg hgv ha.1 hA hx (hg.left.symm ▸ q.start) (mem_image_of_mem _ hiA)

private lemma Route.same_at (p : Route G U P a b) (q : Route H T Q c d)
    (h : Divide H T L R c d z) (he : P.card = Q.card)
    (hf : Passage G P H T a b c d f) (hg : Passage G P H T a b c d g)
    (hv : v ∈ P) (hfv : f v = z) : g v = z := by
  have ht := hg.via h.pass (Finset.Subset.refl _) p.path.1 p.safe.1 p.safe.2.1
  have hid := p.rigid q he hf hg hv ht (hfv.trans (g.apply_symm_apply z).symm)
  rw [hid,g.apply_symm_apply]

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {X Y : Finset V} {K : SimpleGraph V} {k l v : V} {e t : V ≃ V}

/-- Two initial parts have been identified, including the separating
vertex. The other sides may have different shapes. -/
private structure SameStart (G : SimpleGraph V) (U L R : Finset V) (a b z : V)
    (H : SimpleGraph V) (T X Y : Finset V) (c d w : V) (t : V ≃ V) : Prop where
  src : Divide G U L R a b z
  tgt : Divide H T X Y c d w
  prefixMap : Moves G (insert z L) H (insert w X) t
  at_a : t a = c
  at_z : t z = w

private lemma SameStart.back (h : SameStart G U L R a b z H T X Y c d w t) :
    SameStart H T X Y c d w G U L R a b z t.symm :=
  ⟨h.tgt,h.src,h.prefixMap.inverse,t.symm_apply_eq.mpr h.at_a.symm,
    t.symm_apply_eq.mpr h.at_z.symm⟩

private lemma SameStart.on_left (h : SameStart G U L R a b z H T X Y c d w t)
    (hi : i ∈ L) : t i ∈ X :=
  (mem_insert.mp ((h.prefixMap.mem _).mp (mem_insert_of_mem hi))).resolve_left
    (fun he => h.src.away (t.injective (he.trans h.at_z.symm) ▸ hi))

private lemma Divide.exclusive (h : Divide G U L R a b z) :
    Disjoint (insert z L) R := disjoint_insert_left.mpr ⟨h.rev.away,h.sep⟩

private lemma SameStart.splice (h : SameStart G U L R a b z H T X Y c d w t)
    (h₁ : ∀ i ∈ D, f i ∈ R) (h₂ : ∀ i ∈ D, g i ∈ Y) :
    ∃ e : V ≃ V, (∀ i ∈ insert z L, e i = t i) ∧ ∀ i ∈ D, e (f i) = g i := by
  let m (i) := if i ∈ insert z L then t i else g (f.symm i)
  have hl (i) (hi : i ∈ insert z L) : m i = t i := if_pos hi
  have hr (i) (hi : i ∈ D) : m (f i) = g i := by
    rw [show m (f i) = _ from if_neg (disjoint_right.mp h.src.exclusive (h₁ _ hi)),
      f.symm_apply_apply]
  have hne (i) (hi : i ∈ insert z L) (j) (hj : j ∈ D) : m i ≠ m (f j) := by
    rw [hl i hi,hr j hj]
    exact fun he => disjoint_right.mp h.tgt.exclusive (h₂ j hj) (he ▸ (h.prefixMap.mem _).mp hi)
  let S := insert z L ∪ D.image f
  have hinj (i) (hi : i ∈ S) (j) (hj : j ∈ S) (he : m i = m j) : i = j := by
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [hl _ hi,hl _ hj] at he
      exact t.injective he
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact (hne _ hi _ hk he).elim
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact (hne _ hj _ hk he.symm).elim
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [hr _ hl,hr _ hk] at he
    exact congrArg f (g.injective he)
  obtain ⟨e,he⟩ := restrict_perm m hinj
  exact ⟨e,fun i hi => (he _ (mem_union_left _ hi)).trans (hl i hi),
    fun i hi => (he _ (mem_union_right _ (mem_image_of_mem _ hi))).trans (hr i hi)⟩

private structure TailAt (K : SimpleGraph V) (P D : Finset V) (k l v : V)
    (G : SimpleGraph V) (U L R : Finset V) (a b z : V) : Prop where
  div : Divide G U L R a b z
  sub : D ⊆ P
  at_v : v ∈ P
  at_l : l ∈ D
  fixed : ∀ f, Passage K P G U k l a b f → f v = z ∧ ∀ i ∈ P, f i ∈ R ↔ i ∈ D

private lemma TailAt.right (h : TailAt K P D k l v G U L R a b z) (hf : Passage K P G U k l a b f)
    (i) (hi : i ∈ D) : f i ∈ R := ((h.fixed f hf).2 i (h.sub hi)).mpr hi

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {X Y : Finset V} {K : SimpleGraph V} {k l v : V} {e t m : V ≃ V}

private lemma TailAt.make {Q B : Finset V} {a' b' z' : V} {G' : SimpleGraph V} {U' L' R' : Finset V}
    (p : Route K B P k l) (q : Route G U Q a b)
    (h : Divide G U L R a b z) (h' : Divide G' U' L' R' a' b' z')
    (he : P.card = Q.card)
    (hf : Passage K P G U k l a b f) (hg : Passage K P G' U' k l a' b' g)
    (hv : v ∈ P) (hz : f v = z) (hz' : g v = z') :
    TailAt K P (P.filter fun i => g i ∈ R') k l v G U L R a b z := by
  refine ⟨h,filter_subset _ _,hv,mem_filter.mpr ⟨p.safe.2.1,by rw [hg.right]; exact h'.finish⟩,?_⟩
  intro e he'
  have he₁ := p.same_at q h he hf he' hv hz
  refine ⟨he₁,?_⟩
  intro i hi
  simp only [mem_filter,hi,true_and]
  exact ⟨p.rev.agree_side h.rev h'.rev he'.rev hg.rev hv he₁ hz' hi,
    p.rev.agree_side h'.rev h.rev hg.rev he'.rev hv hz' he₁ hi⟩

private def StartsIn (K : SimpleGraph V) (S A : Finset V) (k l : V)
    (G : SimpleGraph V) (U L : Finset V) (a b : V) :=
  ∀ f, Passage K S G U k l a b f → A.image f ⊆ L

private lemma TailAt.cover (h : TailAt K P D k l v G U L R a b z)
    (ht : StartsIn K S A k l G U L a b) (hs : P ⊆ S) (hs' : S ⊆ P ∪ A)
    (hm : Passage K S G U k l a b m) (hi : i ∈ S) :
    m i ∈ insert z L ∨ i ∈ D := by
  rcases mem_union.mp (hs' hi) with hi'|hi'
  · rcases h.div.all _ (hm.sub _ hi) with he|h₁|h₂
    · exact .inl (mem_insert.mpr (.inl he))
    · exact .inl (mem_insert_of_mem h₁)
    exact .inr (((h.fixed m (hm.part hs)).2 _ hi').mp h₂)
  exact .inl (mem_insert_of_mem (ht _ hm (mem_image_of_mem _ hi')))

private lemma SameStart.carry (h : SameStart G U L R a b z H T X Y c d w t)
    (h₁ : TailAt K P D k l v G U L R a b z) (h₂ : TailAt K P D k l v H T X Y c d w)
    (hf : Passage K P G U k l a b f) (hg : Passage K P H T k l c d g)
    (he : ∀ i ∈ insert z L, e i = t i) (he' : ∀ i ∈ D, e (f i) = g i)
    (ht : StartsIn K S A k l G U L a b) (hs : P ⊆ S) (hs' : S ⊆ P ∪ A)
    (hm : Passage K S G U k l a b m) (hm' : ∀ i ∈ D, m i = f i) :
    Passage K S H T k l c d (m.trans e) := by
  have h₃ (i) (hi : i ∈ S) := h₁.cover ht hs hs' hm hi
  have h₄ (i) (hi : i ∈ D) : e (m i) = g i := by rw [hm' _ hi,he' _ hi]
  have cross (i) (hi : m i ∈ insert z L) (j) (hj : j ∈ D) :
      G.Adj (m i) (m j) ↔ H.Adj (e (m i)) (e (m j)) := by
    rw [he _ hi,h₄ _ hj,hm' _ hj]
    rcases mem_insert.mp hi with hmi|hmi
    · rw [hmi,h.at_z,← (h₁.fixed _ hf).1,← (h₂.fixed _ hg).1]
      exact (hf.copy _ h₁.at_v _ (h₁.sub hj)).symm.trans (hg.copy _ h₁.at_v _ (h₁.sub hj))
    exact iff_of_false (h.src.no_edge hmi (h₁.right hf _ hj))
      (h.tgt.no_edge (h.on_left hmi) (h₂.right hg _ hj))
  constructor
  · intro i hi j hj
    change K.Adj i j ↔ H.Adj (e (m i)) (e (m j))
    rcases h₃ i hi with hi'|hi' <;> rcases h₃ j hj with hj'|hj'
    · rw [he _ hi',he _ hj']
      exact (hm.copy _ hi _ hj).trans (h.prefixMap.adj _ hi' _ hj')
    · exact (hm.copy _ hi _ hj).trans (cross _ hi' _ hj')
    · rw [K.adj_comm,H.adj_comm]
      exact (hm.copy _ hj _ hi).trans (cross _ hj' _ hi')
    rw [h₄ _ hi',h₄ _ hj']
    exact hg.copy _ (h₁.sub hi') _ (h₁.sub hj')
  · intro i hi
    change e (m i) ∈ T
    rcases h₃ i hi with hi'|hi'
    · rw [he _ hi']
      exact (insert_subset h.tgt.mid h.tgt.in_left) ((h.prefixMap.mem _).mp hi')
    rw [h₄ _ hi']
    exact hg.sub _ (h₁.sub hi')
  · rw [Equiv.trans_apply,hm.left,he _ (mem_insert_of_mem h.src.start),h.at_a]
  exact (h₄ _ h₁.at_l).trans hg.right

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {X Y : Finset V} {k l v w : V}

private lemma SameStart.fiber (h : SameStart G U L R a b z H T X Y c d w t)
    (h₁ : TailAt K P D k l v G U L R a b z) (h₂ : TailAt K P D k l v H T X Y c d w)
    (hf : Passage K P G U k l a b f) (hg : Passage K P H T k l c d g)
    (ht : StartsIn K S A k l G U L a b) (ht' : StartsIn K S A k l H T X c d)
    (hs : P ⊆ S) (hs' : S ⊆ P ∪ A) :
    fiberSum D (Passage K S G U k l a b) f = fiberSum D (Passage K S H T k l c d) g := by
  obtain ⟨e,he,he'⟩ := h.splice (h₁.right hf) (h₂.right hg)
  apply fiberSum.transport he'
  intro m hm
  refine ⟨fun hv => h.carry h₁ h₂ hf hg he he' ht hs hs' hv hm,?_⟩
  intro hv
  have hi (i) (hi : i ∈ insert w X) : e.symm i = t.symm i := by
    apply e.symm_apply_eq.mpr
    rw [he _ ((h.prefixMap.inverse.mem _).mp hi),t.apply_symm_apply]
  have hj (i) (hi : i ∈ D) : e.symm (g i) = f i := e.symm_apply_eq.mpr (he' i hi).symm
  have hh := h.back.carry h₂ h₁ hg hf hi hj ht' hs hs' hv
    (fun i hi => (congrArg e (hm i hi)).trans (he' i hi))
  rwa [show (m.trans e).trans e.symm = m by ext; simp] at hh

private lemma SameStart.totals (h : SameStart G U L R a b z H T X Y c d w t)
    (h₁ : TailAt K P D k l v G U L R a b z) (h₂ : TailAt K P D k l v H T X Y c d w)
    (ht : StartsIn K (P ∪ A) A k l G U L a b)
    (ht' : StartsIn K (P ∪ A) A k l H T X c d)
    (hf : ∃ f, Passage K P G U k l a b f)
    (he : tally (Passage K P G U k l a b) = tally (Passage K P H T k l c d)) :
    tally (Passage K (P ∪ A) G U k l a b) = tally (Passage K (P ∪ A) H T k l c d) := by
  have hg : StartsIn K P ∅ k l G U L a b := by intro f _; simp
  have hh : StartsIn K P ∅ k l H T X c d := by intro f _; simp
  refine match_fibers (P := D) (fun _ h => h.part subset_union_left)
    (fun _ h => h.part subset_union_left) hf he ?_
  intro f g hf hg'
  exact ⟨h.fiber h₁ h₂ hf hg' hg hh (Finset.Subset.refl _) subset_union_left,
    h.fiber h₁ h₂ hf hg' ht ht' subset_union_left (Finset.Subset.refl _)⟩

omit [Fintype V] in
private lemma FirstCut.same (h : FirstCut G U L R a b z) (k : Divide H T X Y c d w)
    (p : Route G U P a b) (hf : Passage G (P ∪ L) H T a b c d f) (hc : X.card ≤ L.card) :
    SameStart G U L R a b z H T X Y c d w f := by
  obtain ⟨hL,hz⟩ := h.full p k hf hc
  have hP := h.toDivide.pass _ p.sub p.path.1 p.safe.1 p.safe.2.1
  have ht := hf.copy.image.part (insert_subset (mem_union_left _ hP) subset_union_right)
  rw [image_insert,hL,hz] at ht
  exact ⟨h.toDivide,k,ht,hf.left,hz⟩

omit [Fintype V] in
private lemma FirstCut.into (h : FirstCut K B A C k l v) (p : Route K B P k l)
    (m : Divide G U L R a b z) : StartsIn K (P ∪ A) A k l G U L a b :=
  fun _ hf => h.contains p m hf

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {w v : V} {X Y : Finset V}

private def pairSum (G : SimpleGraph V) (P : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) :=
  tally (Passage G P H T a b c d) + tally (Passage G P H T a b d c)

private def Survey (G : SimpleGraph V) (U : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) :=
  ∀ P, P ⊂ U → SafePair G P a b → Linked G P →
    pairSum G P a b G U a b = pairSum G P a b H T c d

private lemma pairSum.reverse (G : SimpleGraph V) (P : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) :
    pairSum G P b a H T c d = pairSum G P a b H T c d := by
  have he (i j : V) : tally (Passage G P H T b a i j) = tally (Passage G P H T a b j i) :=
    tally_equiv (Equiv.refl _) fun _ => ⟨fun k => k.rev,fun k => Passage.rev k⟩
  unfold pairSum
  rw [he,he,add_comm]

private lemma pairSum.other (G : SimpleGraph V) (P : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) :
    pairSum G P a b H T d c = pairSum G P a b H T c d := Nat.add_comm _ _

private lemma Survey.reverse (h : Survey G U a b H T c d) : Survey G U b a H T c d := by
  intro P hp ht hl
  rw [pairSum.reverse,pairSum.reverse G P a b H,pairSum.other]
  exact h _ hp ht.rev hl

private lemma Survey.other (h : Survey G U a b H T c d) : Survey G U a b H T d c := by
  intro P hp ht hl
  rw [pairSum.other G P a b H]
  exact h _ hp ht hl

omit [Fintype V] in
private lemma Passage.ident (G : SimpleGraph V) (a b : V) (hp : P ⊆ U) :
    Passage G P G U a b a b (Equiv.refl _) :=
  ⟨fun _ _ _ _ => Iff.rfl,fun _ hi => hp hi,rfl,rfl⟩

private lemma pass_positive (hf : Passage G P H T a b c d f) : 0 < tally (Passage G P H T a b c d) := by
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨f,mem_univ _,?_⟩
  rw [if_pos hf]; decide

private lemma Survey.look (h : Survey G U a b H T c d)
    (hp : P ⊂ U) (ht : SafePair G P a b) (hl : Linked G P) :
    (∃ f, Passage G P H T a b c d f) ∨ ∃ f, Passage G P H T a b d c f := by
  have he := h P hp ht hl
  unfold pairSum at he
  have hpos := pass_positive (Passage.ident G a b hp.1)
  by_cases hv : 0 < tally (Passage G P H T a b c d)
  · exact .inl (count_pos hv)
  exact .inr (count_pos (by omega))

private lemma Survey.panel (h : Survey G U a b H T c d) (p : Route G U P a b)
    (k : Divide G U L R a b z) (hg : Thick G U) (hl : Linked G L) :
    pairSum G (P ∪ L) a b G U a b = pairSum G (P ∪ L) a b H T c d :=
  h _ (k.panel p hg).1 (k.panel p hg).2 (p.path.1.join_at hl p.safe.1 k.start)

private lemma Survey.open_side (h : Survey G U a b H T c d) (p : Route G U P a b)
    (k : Divide G U L R a b z) (hg : Thick G U) (hl : Linked G L) :
    (∃ f, Passage G (P ∪ L) H T a b c d f) ∨ ∃ f, Passage G (P ∪ L) H T a b d c f :=
  h.look (k.panel p hg).1 (k.panel p hg).2 (p.path.1.join_at hl p.safe.1 k.start)

private lemma Route.turn_count (p : Route G U P a b) (H : SimpleGraph V) (T : Finset V) (c d : V) :
    tally (Passage G P H T a b c d) = tally (Passage G P H T a b d c) := by
  obtain ⟨e,he,ha,hb⟩ := p.path.equate p.rev.path rfl
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun f => e.trans f,fun f => e.symm.trans f,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro f
  constructor
  · intro hf
    exact ⟨fun i hi j hj => (he.adj _ hi _ hj).trans
      (hf.copy _ ((he.mem _).mp hi) _ ((he.mem _).mp hj)),
      fun _ hi => hf.sub _ ((he.mem _).mp hi),(congrArg f ha).trans hf.right,
      (congrArg f hb).trans hf.left⟩
  intro hf
  have hi := he.inverse
  have ht : Passage G P H T a b c d (E.symm (E f)) := by
    exact ⟨fun i hv j hw => (hi.adj _ hv _ hw).trans
      (hf.copy _ ((hi.mem _).mp hv) _ ((hi.mem _).mp hw)),
      fun _ hv => hf.sub _ ((hi.mem _).mp hv),
      (congrArg (E f) (e.symm_apply_eq.mpr hb.symm)).trans hf.right,
      (congrArg (E f) (e.symm_apply_eq.mpr ha.symm)).trans hf.left⟩
  rwa [E.symm_apply_apply] at ht

omit [Fintype V] in
private lemma Route.lt_thick (p : Route G U P a b) (hg : Thick G U) : P ⊂ U :=
  ⟨p.sub,fun h => p.path.tip_degree.not_gt ((hg _ (p.sub p.safe.2.1)).trans
    (card_le_card (nbr_le _ _ h)))⟩

private lemma Survey.count_path (h : Survey G U a b H T c d) (p : Route G U P a b)
    (hg : Thick G U) :
    tally (Passage G P G U a b a b) = tally (Passage G P H T a b c d) := by
  have he := h _ (p.lt_thick hg) p.safe p.path.1
  unfold pairSum at he
  rw [← p.turn_count G U a b,← p.turn_count H T c d] at he
  omega

private lemma Survey.route_le (h : Survey G U a b H T c d) (p : Route G U P a b)
    (q : Route H T Q c d) (hg : Thick G U) : Q.card ≤ P.card := by
  have hp := pass_positive (Passage.ident G a b p.sub)
  rw [h.count_path p hg] at hp
  obtain ⟨f,hf⟩ := count_pos hp
  have hh := Finset.Subset.refl P
  have he := q.least _ (hf.into hh) (hf.along hh p.path.1)
    (hf.left ▸ mem_image_of_mem _ p.safe.1) (hf.right ▸ mem_image_of_mem _ p.safe.2.1)
  rwa [card_image_of_injective _ f.injective] at he

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {w v : V} {X Y : Finset V}

omit [Fintype V] in
private lemma Passage.transport (h : Passage G P H T a b c d f)
    (he : Moves G P G P e) (ha : e b = a) (hb : e a = b) :
    Passage G P H T b a c d (e.trans f) :=
  ⟨fun _ hi _ hj => (he.adj _ hi _ hj).trans
      (h.copy _ ((he.mem _).mp hi) _ ((he.mem _).mp hj)),
    fun _ hi => h.sub _ ((he.mem _).mp hi),
    (congrArg f ha).trans h.left,(congrArg f hb).trans h.right⟩

private lemma SameStart.other_total (h : SameStart G U L R a b z H T X Y c d w f)
    (hs : Survey G U a b H T c d) (hg : Thick G U)
    (p : Route G U P a b) (q : Route H T Q c d) (he : P.card = Q.card)
    (hf : Passage G P H T a b c d f) (k : FirstCut G U A B b a v) :
    tally (Passage G (P ∪ A) G U b a a b) = tally (Passage G (P ∪ A) H T b a c d) := by
  obtain ⟨e,hm,ha,hb⟩ := p.rev.path.equate p.path rfl
  have h₁ : Passage G P G U b a a b e :=
    ⟨hm.adj,fun _ hi => p.sub ((hm.mem _).mp hi),ha,hb⟩
  have h₂ := hf.transport hm ha hb
  have hz : e.symm z ∈ P := (hm.inverse.mem z).mp
    (h.src.pass _ p.sub p.path.1 p.safe.1 p.safe.2.1)
  have hz' : (e.trans f) (e.symm z) = w := by
    rw [Equiv.trans_apply,e.apply_symm_apply,h.at_z]
  have h₃ := TailAt.make p.rev p h.src h.src rfl h₁ h₁ hz
    (e.apply_symm_apply _) (e.apply_symm_apply _)
  have h₄ := TailAt.make p.rev q h.tgt h.src he h₂ h₁ hz hz' (e.apply_symm_apply _)
  have hc := hs.reverse.count_path p.rev hg
  rw [p.rev.turn_count G U b a] at hc
  exact h.totals h₃ h₄ (k.into p.rev h.src) (k.into p.rev h.tgt) ⟨_,h₁⟩ hc

private lemma SameStart.other_end (h : SameStart G U L R a b z H T X Y c d w f)
    (hs : Survey G U a b H T c d) (hg : Thick G U)
    (p : Route G U P a b) (q : Route H T Q c d) (he : P.card = Q.card)
    (hf : Passage G P H T a b c d f) (k : FirstCut G U A B b a v) :
    ∃ g, Passage G (P ∪ A) H T b a d c g := by
  have ht := hs.reverse.other.panel p.rev k.toDivide hg k.conn
  unfold pairSum at ht
  rw [h.other_total hs hg p q he hf k] at ht
  apply count_pos
  rw [← Nat.add_right_cancel ht]
  exact pass_positive (Passage.ident _ _ _ (k.toDivide.panel p.rev hg).1.1)

private def EndIso (G : SimpleGraph V) (U : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) :=
  ∃ f, Moves G U H T f ∧ ((f a = c ∧ f b = d) ∨ (f a = d ∧ f b = c))

omit [Fintype V] in
private lemma EndIso.inv (h : EndIso G U a b H T c d) : EndIso H T c d G U a b := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨f.symm,hf.inverse,?_⟩
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inl ⟨f.symm_apply_eq.mpr ha.symm,f.symm_apply_eq.mpr hb.symm⟩
  exact .inr ⟨f.symm_apply_eq.mpr hb.symm,f.symm_apply_eq.mpr ha.symm⟩

omit [Fintype V] in
private lemma EndIso.other (h : EndIso G U a b H T c d) : EndIso G U a b H T d c := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,or_comm.mp h⟩

omit [Fintype V] in
private lemma EndIso.rev (h : EndIso G U a b H T c d) : EndIso G U b a H T c d :=
  h.inv.other.inv

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {w v w' : V} {X Y A' B' : Finset V}

private structure Rail (G : SimpleGraph V) (U : Finset V) (a b : V) : Prop where
  thick : Thick G U
  clean : CleanRun G U a b
  link : Linked G U
  cut : ∃ L R z, Divide G U L R a b z

omit [Fintype V] in
private lemma Rail.rev (h : Rail G U a b) : Rail G U b a := by
  obtain ⟨L,R,z,k⟩ := h.cut
  exact ⟨h.thick,h.clean.rev,h.link,_,_,_,k.rev⟩

omit [Fintype V] in
private lemma Rail.first (h : Rail G U a b) : ∃ L R z, FirstCut G U L R a b z := by
  obtain ⟨L,R,z,k⟩ := h.cut
  exact first_exists k h.clean h.link

omit [Fintype V] in
private lemma Rail.path (h : Rail G U a b) : ∃ P, Route G U P a b := by
  obtain ⟨L,R,z,k⟩ := h.cut
  exact choose_route h.link k.at_left.1 k.rev.at_left.1

omit [Fintype V] in
private lemma Rail.attach (h : Rail G U a b) (p : Route G U P a b) (q : Route H T Q c d)
    (hU : U.card = T.card) (he : P.card = Q.card)
    (k : FirstCut G U L R a b z) (m : Divide H T X Y c d w)
    (hc : X.card ≤ L.card)
    (hf : Passage G (P ∪ L) H T a b c d f) (hg : Passage G (P ∪ R) H T a b c d g) :
    EndIso G U a b H T c d := by
  have hz := k.toDivide.pass _ p.sub p.path.1 p.safe.1 p.safe.2.1
  have h₁ := (k.full p m hf hc).2
  have h₂ := p.same_at q m he (hf.part subset_union_left) (hg.part subset_union_left) hz h₁
  obtain ⟨e,he,ha,hb⟩ := k.toDivide.weld k.conn (k.toDivide.rev.start_side h.clean.rev)
    m hU hz hf hg h₁ h₂
  exact ⟨e,he,.inl ⟨ha,hb⟩⟩

private lemma Rail.finish (h : Rail G U a b)
    (hs : Survey G U a b H T c d) (p : Route G U P a b) (q : Route H T Q c d)
    (hU : U.card = T.card) (he : P.card = Q.card)
    (k : FirstCut G U L R a b z) (m : FirstCut H T X Y c d w)
    (k' : FirstCut G U A B b a v) (m' : FirstCut H T A' B' d c w')
    (hc : X.card = L.card) (hc' : A'.card ≤ A.card) (hm' : A'.card ≤ L.card)
    (hf : Passage G (P ∪ L) H T a b c d f) :
    EndIso G U a b H T c d := by
  rcases hs.reverse.open_side p.rev k.toDivide.rev h.thick
    (k.toDivide.rev.start_side h.clean.rev) with ⟨g,hg⟩|⟨g,hg⟩
  swap
  · exact h.attach p q hU he k m.toDivide hc.le hf hg.rev
  have h₁ := k.same m.toDivide p hf hc.le
  obtain ⟨e,ht⟩ := h₁.other_end hs h.thick p q he (hf.part subset_union_left) k'
  rcases hs.open_side p k'.toDivide.rev h.thick (k'.toDivide.rev.start_side h.clean)
    with ⟨i,hi⟩|⟨i,hi⟩
  · exact (h.rev.attach p.rev q.rev hU he k' m'.toDivide hc' ht hi.rev).other.rev
  have h₂ := k.before_last k'.toDivide h.clean
  have hi' := hi.part (show P ∪ L ⊆ P ∪ B from union_subset subset_union_left
    (h₂.trans subset_union_right))
  exact (h.attach p q.rev hU he k m'.toDivide hm' hi' hg.rev).other

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {w v w' : V} {X Y A' B' : Finset V}

private lemma Rail.matched (h : Rail G U a b) (h' : Rail H T c d)
    (hs : Survey G U a b H T c d) (hs' : Survey H T c d G U a b)
    (p : Route G U P a b) (q : Route H T Q c d)
    (hU : U.card = T.card)
    (k : FirstCut G U L R a b z) (m : FirstCut H T X Y c d w)
    (k' : FirstCut G U A B b a v) (m' : FirstCut H T A' B' d c w')
    (hx : X.card ≤ L.card) (ha : A.card ≤ L.card) (ha' : A'.card ≤ L.card)
    (hf : Passage G (P ∪ L) H T a b c d f) :
    EndIso G U a b H T c d := by
  have he := le_antisymm (hs'.route_le q p h'.thick) (hs.route_le p q h.thick)
  have hl := (k.full p m.toDivide hf hx).1
  have hc : X.card = L.card := by rw [← hl,card_image_of_injective _ f.injective]
  rcases le_total A'.card A.card with ht|ht
  · exact h.finish hs p q hU he k m k' m' hc ht ha' hf
  have q' := p.carry q he (hf.part subset_union_left)
  have hh := hf.back (k.toDivide.panel p h.thick).1.1
  rw [image_union,hl] at hh
  exact (h'.finish hs' q' p hU.symm (card_image_of_injective _ f.injective)
    m k m' k' hc.symm ht (ha.trans hc.ge) hh).inv

private lemma Rail.largest (h : Rail G U a b) (h' : Rail H T c d)
    (hs : Survey G U a b H T c d) (hs' : Survey H T c d G U a b)
    (hU : U.card = T.card)
    (k : FirstCut G U L R a b z) (m : FirstCut H T X Y c d w)
    (k' : FirstCut G U A B b a v) (m' : FirstCut H T A' B' d c w')
    (hx : X.card ≤ L.card) (ha : A.card ≤ L.card) (ha' : A'.card ≤ L.card) :
    EndIso G U a b H T c d := by
  obtain ⟨P,p⟩ := h.path
  obtain ⟨Q,q⟩ := h'.path
  rcases hs.open_side p k.toDivide h.thick k.conn with ⟨f,hf⟩|⟨f,hf⟩
  · exact h.matched h' hs hs' p q hU k m k' m' hx ha ha' hf
  exact (h.matched h'.rev hs.other hs'.reverse p q.rev hU k m' k' m ha' ha hx hf).other

/-- Unordered end reconstruction when there is a separating vertex
between the ends and all vertices have at least two neighbors. -/
private lemma Rail.recover (h : Rail G U a b) (h' : Rail H T c d)
    (hs : Survey G U a b H T c d) (hs' : Survey H T c d G U a b)
    (hU : U.card = T.card) : EndIso G U a b H T c d := by
  obtain ⟨L,R,z,k⟩ := h.first
  obtain ⟨A,B,v,k'⟩ := h.rev.first
  obtain ⟨X,Y,w,m⟩ := h'.first
  obtain ⟨A',B',w',m'⟩ := h'.rev.first
  rcases le_total (max X.card A'.card) (max L.card A.card) with h₁|h₁
  · rcases le_total A.card L.card with h₂|h₂
    · rw [max_eq_left h₂] at h₁
      exact h.largest h' hs hs' hU k m k' m' (le_of_max_le_left h₁) h₂ (le_of_max_le_right h₁)
    rw [max_eq_right h₂] at h₁
    exact (h.rev.largest h' hs.reverse hs'.other hU k' m k m'
      (le_of_max_le_left h₁) h₂ (le_of_max_le_right h₁)).rev
  rcases le_total A'.card X.card with h₂|h₂
  · rw [max_eq_left h₂] at h₁
    exact (h'.largest h hs' hs hU.symm m k m' k'
      (le_of_max_le_left h₁) h₂ (le_of_max_le_right h₁)).inv
  rw [max_eq_right h₂] at h₁
  exact (h'.rev.largest h hs'.reverse hs.other hU.symm m' k m k'
    (le_of_max_le_left h₁) h₂ (le_of_max_le_right h₁)).rev.inv

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {J : SimpleGraph V}

private def Face (G : SimpleGraph V) (P : Finset V) (H : SimpleGraph V) (T : Finset V) (a b c d : V) :=
  fun f => Passage G P H T a b c d f ∨ Passage G P H T a b d c f

private lemma face_eq (G : SimpleGraph V) (P : Finset V) (H : SimpleGraph V) (T : Finset V)
    (a b : V) (hn : c ≠ d) :
    tally (Face G P H T a b c d) = pairSum G P a b H T c d := by
  unfold pairSum tally Face
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : Passage G P H T a b c d f
  · have hg : ¬ Passage G P H T a b d c f :=
      fun hg => hn (hf.left.symm.trans hg.left)
    simp [hf,hg]
  simp [hf]

omit [Fintype V] in
private lemma face_uses (G H : SimpleGraph V) (T : Finset V) (ha : a ∈ P) (hb : b ∈ P)
    (c d : V) : Uses P T (Face G P H T a b c d) := by
  have step {f g : V ≃ V} {c d : V} (he : ∀ i ∈ P, f i = g i)
      (h : Passage G P H T a b c d f) : Passage G P H T a b c d g := by
    refine ⟨?_,fun i hi => (he i hi) ▸ h.sub i hi,
      (he _ ha).symm.trans h.left,(he _ hb).symm.trans h.right⟩
    intro i hi j hj
    rw [← he i hi,← he j hj]
    exact h.copy _ hi _ hj
  constructor
  · intro f h
    exact h.elim (fun h => h.into (Finset.Subset.refl _)) (fun h => h.into (Finset.Subset.refl _))
  intro f g he
  have he' : ∀ i ∈ P, g i = f i := fun _ hi => (he _ hi).symm
  exact ⟨Or.imp (step he) (step he),Or.imp (step he') (step he')⟩

omit [Fintype V] in
private lemma SameInside.move (g : SameInside G K a b) (h : SameInside H J c d)
    (ha : f a = c) (hb : f b = d) (he : K.Adj a b ↔ J.Adj c d)
    (hf : CopyPart G P H f) : CopyPart K P J f := by
  have hi (i) (hi : i ∈ P) (h₁ : i ≠ a) (h₂ : i ≠ b) (j) (hj : j ∈ P) :
      K.Adj i j ↔ J.Adj (f i) (f j) := by
    rw [← g _ h₁ h₂ _,hf _ hi _ hj,h _ (by rw [← ha]; exact f.injective.ne h₁)
      (by rw [← hb]; exact f.injective.ne h₂)]
  intro i hi' j hj
  by_cases h₁ : i = a ∨ i = b
  swap
  · exact hi _ hi' (not_or.mp h₁).1 (not_or.mp h₁).2 _ hj
  by_cases h₂ : j = a ∨ j = b
  swap
  · rw [K.adj_comm,J.adj_comm]; exact hi _ hj (not_or.mp h₂).1 (not_or.mp h₂).2 _ hi'
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · simp [h₁,h₂]
  · rw [h₁,h₂,ha,hb]; exact he
  · rw [h₁,h₂,ha,hb,K.adj_comm,J.adj_comm]; exact he
  simp [h₁,h₂]

omit [Fintype V] in
private lemma Face.change (hf : Face G P H T a b c d f)
    (g : SameInside G K a b) (h : SameInside H J c d) (he : K.Adj a b ↔ J.Adj c d) :
    Face K P J T a b c d f := by
  rcases hf with hf|hf
  · exact .inl ⟨g.move h hf.left hf.right he hf.copy,hf.sub,hf.left,hf.right⟩
  exact .inr ⟨g.move h.rev hf.left hf.right (he.trans (J.adj_comm _ _)) hf.copy,
    hf.sub,hf.left,hf.right⟩

private structure Stand (G : SimpleGraph V) (U : Finset V) (u x a b : V) : Prop
    extends PairRoot G u x a b where
  off : ∀ i, i ∈ U ↔ i ≠ u ∧ i ≠ x

private lemma Stand.rev (r : Stand G U u x a b) : Stand G U u x b a :=
  ⟨r.toPairRoot.rev,r.off⟩

private lemma Stand.pin (r : Stand G U u x a b) : a ∈ U :=
  (r.off _).mpr ⟨(pins_mem.mp r.toPairRoot.left).1,r.toPairRoot.edge.ne'⟩

private lemma Stand.nox (r : Stand G U u x a b) : x ∉ U := fun h => ((r.off _).mp h).2 rfl

private lemma Stand.nou (r : Stand G U u x a b) : u ∉ U := fun h => ((r.off _).mp h).1 rfl

private lemma Stand.contact (r : Stand G U u x a b) (hi : i ∈ U) :
    G.Adj x i ↔ i = a ∨ i = b := by
  have h := (pins_mem (G := G) (x := x) (u := u) (i := i))
  rw [r.pins_eq,mem_insert,mem_singleton,and_iff_right ((r.off _).mp hi).1] at h
  exact h.symm

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

omit [Fintype V] in
private lemma CopyPart.add_tip (h : CopyPart G P H f) (he : ∀ i ∈ P, G.Adj a i ↔ H.Adj (f a) (f i)) :
    CopyPart G (insert a P) H f := by
  intro i hi j hj
  rcases mem_insert.mp hi with h₁|h₁ <;> rcases mem_insert.mp hj with h₂|h₂
  · simp [h₁,h₂]
  · rw [h₁]; exact he _ h₂
  · rw [h₂,G.adj_comm,H.adj_comm]; exact he _ h₁
  exact h _ h₁ _ h₂

private lemma Stand.expand (r : Stand G U u x a b) (s : Stand H U u x c d)
    (hs : P ⊆ U) (hf : Face G P H U a b c d f) (hu : f u = u) (hx : f x = x) :
    CopyPart G (insert u (insert x P)) H f := by
  have hm (c d) (s : Stand H U u x c d) (hf : Passage G P H U a b c d f) :
      CopyPart G (insert x P) H f := by
    apply hf.copy.add_tip
    intro i hi
    rw [hx,r.contact (hs hi),s.contact (hf.sub _ hi),← hf.left,← hf.right,
        f.injective.eq_iff,f.injective.eq_iff]
  apply (hf.elim (hm _ _ s) (hm _ _ s.rev)).add_tip
  intro i _
  rw [hu,r.leaf,s.leaf]
  exact ⟨fun e => by rw [e,hx],fun e => f.injective (e.trans hx.symm)⟩

private lemma Stand.compress (r : Stand G U u x a b) (s : Stand H U u x c d)
    (hs : P ⊆ U) (ha : a ∈ P) (hb : b ∈ P)
    (hf : pointed (CopyPart G (insert u (insert x P)) H) u u f) :
    nail (Face G P H U a b c d) u x u x f := by
  have hi : x ∈ insert u (insert x P) := mem_insert_of_mem (mem_insert_self _ _)
  have hx := (hf.1 u (mem_insert_self _ _) x hi).mp r.leaf.edge
  rw [hf.2,s.leaf] at hx
  have hv (i) (hi : i ∈ P) : f i ∈ U :=
    (s.off _).mpr ⟨fun e => ((r.off _).mp (hs hi)).1 (f.injective (e.trans hf.2.symm)),
      fun e => ((r.off _).mp (hs hi)).2 (f.injective (e.trans hx.symm))⟩
  have h₁ : P ⊆ insert u (insert x P) := (subset_insert _ _).trans (subset_insert _ _)
  have h₂ : CopyPart G P H f := fun _ hi _ hj => hf.1 _ (h₁ hi) _ (h₁ hj)
  have h₃ (i) (hi' : i ∈ P) (he : G.Adj x i) : f i = c ∨ f i = d :=
    (s.contact (hv _ hi')).mp (hx ▸ (hf.1 _ hi _ (h₁ hi')).mp he)
  refine ⟨⟨?_,hf.2⟩,hx⟩
  have hfa := h₃ a ha r.toPairRoot.edge
  have hfb := h₃ b hb r.toPairRoot.rev.edge
  rcases hfa with hfa|hfa
  · exact .inl ⟨h₂,hv,hfa,hfb.resolve_left fun h => r.ne (f.injective (hfa.trans h.symm))⟩
  exact .inr ⟨h₂,hv,hfa,hfb.resolve_right fun h => r.ne (f.injective (hfa.trans h.symm))⟩

private lemma Stand.sound (r : Stand G U u x a b) (hk : SameInside G K a b)
    (hsub : ∀ i j, K.Adj i j → G.Adj i j)
    (hp : P ⊆ U) (hs : SafePair K P a b) (hl : Linked K P) :
    Sound G (insert u (insert x P)) u := by
  have sw (i j : V) (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j)
      (he : G.Adj x i) :
      2 ≤ (nbr G (insert u (insert x P)) i).card := by
    obtain ⟨v,hv,w,hw,_,he'⟩ := hl.out (singleton_subset_iff.mpr hi)
      (mem_singleton_self _) hj (fun h => hne (mem_singleton.mp h).symm)
    rw [mem_singleton.mp hv] at he'
    exact at_least_two (mem_insert_of_mem (mem_insert_self _ _))
      (mem_insert_of_mem (mem_insert_of_mem hw)) ((r.off _).mp (hp hw)).2.symm he.symm
      (hsub _ _ he')
  refine ⟨mem_insert_self _ _,?_⟩
  intro i hi hne
  rcases mem_insert.mp ((mem_insert.mp hi).resolve_left hne) with e|hi
  · rw [e]
    exact at_least_two (mem_insert_of_mem (mem_insert_of_mem hs.1))
      (mem_insert_of_mem (mem_insert_of_mem hs.2.1)) r.ne r.toPairRoot.edge r.toPairRoot.rev.edge
  by_cases ha : i = a
  · rw [ha]; exact sw _ _ hs.1 hs.2.1 r.ne r.toPairRoot.edge
  by_cases hb : i = b
  · rw [hb]; exact sw _ _ hs.2.1 hs.1 r.ne.symm r.toPairRoot.rev.edge
  refine (hs.2.2 _ hi ha hb).trans (card_le_card ?_)
  intro j hj
  exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_filter.mp hj).1),
    (hk _ ha hb _).mpr (mem_filter.mp hj).2⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {J : SimpleGraph V}

private lemma Stand.view (r : Stand G U u x a b) (s : Stand H U u x c d)
    (hp : P ⊆ U) (ha : a ∈ P) (hb : b ∈ P)
    (hf : SameInside G K a b) (hg : SameInside H J c d)
    (he : K.Adj a b ↔ J.Adj c d) (he' : G.Adj a b ↔ H.Adj c d) :
    tally (pointed (CopyPart G (insert u (insert x P)) H) u u) =
      tally (nail (Face K P J U a b c d) u x u x) := by
  apply congrArg tally
  funext f
  apply propext
  constructor
  · intro h
    obtain ⟨⟨h',hu⟩,hx⟩ := r.compress s hp ha hb h
    exact ⟨⟨h'.change hf hg he,hu⟩,hx⟩
  rintro ⟨⟨h,hu⟩,hx⟩
  exact ⟨r.expand s hp (h.change hf.symm hg.symm he') hu hx,hu⟩

private lemma Aligned.survey (h : Aligned G H σ U u x) (r : PairRoot G u x a b)
    (s : PairRoot H u x c d) (hf : SameInside G K a b) (hg : SameInside H J c d)
    (hsub : ∀ i j, K.Adj i j → G.Adj i j)
    (he : K.Adj a b ↔ J.Adj c d) (he' : G.Adj a b ↔ H.Adj c d) :
    Survey K U a b J U c d := by
  have r' : Stand G U u x a b := ⟨r,h.part⟩
  have s' : Stand H U u x c d := ⟨s,h.part⟩
  intro P hp hP hl
  have hs : insert u (insert x P) ≠ univ := by
    intro h'
    apply hp.2
    intro i hi
    have hi' : i ∈ insert u (insert x P) := by rw [h']; exact mem_univ _
    exact (mem_insert.mp ((mem_insert.mp hi').resolve_left ((h.part _).mp hi).1)).resolve_left
      ((h.part _).mp hi).2
  have hh := h.deck.marked hs (r'.sound hf hsub hp.1 hP hl) h.leaf.deg
  rw [h.at_u,r'.view r' hp.1 hP.1 hP.2.1 hf hf Iff.rfl Iff.rfl,
    r'.view s' hp.1 hP.1 hP.2.1 hf hg he he'] at hh
  rw [← face_eq _ _ _ _ _ _ r.ne,← face_eq _ _ _ _ _ _ s.ne]
  exact (face_uses K K U hP.1 hP.2.1 a b).unpin (face_uses K J U hP.1 hP.2.1 c d)
    (fun h => r'.nou (hp.1 h)) (fun h => r'.nox (hp.1 h)) r.leaf.ne
    r'.nou r'.nox r.leaf.ne r'.nou r'.nox r.leaf.ne hh

private lemma Stand.up (r : Stand G U u x a b) (s : Stand H U u x c d)
    (hf : SameInside G K a b) (hg : SameInside H J c d)
    (he : G.Adj a b ↔ H.Adj c d) (h : EndIso K U a b J U c d) : Nonempty (G ≃g H) := by
  obtain ⟨f,hf',hf''⟩ := h
  have hm : Face K U J U a b c d f := by
    rcases hf'' with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact .inl ⟨hf'.adj,fun _ hi => (hf'.mem _).mp hi,ha,hb⟩
    exact .inr ⟨hf'.adj,fun _ hi => (hf'.mem _).mp hi,ha,hb⟩
  have h₁ := face_uses G H U r.pin r.rev.pin c d
  have h₂ := h₁.put r.nou r.nou ⟨_,hm.change hf.symm hg.symm he⟩
  have h₃ : x ∉ insert u U := by simp [r.leaf.ne.symm,r.nox]
  obtain ⟨k,⟨hk,hku⟩,hkx⟩ := (h₁.add _ _).put h₃ h₃ h₂
  have h₄ : insert u (insert x U) = univ := by
    ext i
    simp only [mem_insert,r.off,mem_univ]
    tauto
  have hc := r.expand s (Finset.Subset.refl _) hk hku hkx
  rw [h₄] at hc
  exact ⟨⟨k,fun {i j} => (hc i (mem_univ _) j (mem_univ _)).symm⟩⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private lemma Stand.inner (r : Stand G U u x a b) : innerPair U a b = (shell G x)ᶜ := by
  ext i
  rw [inner_iff,mem_compl]
  constructor
  · rintro ⟨hi,hia,hib⟩ h
    rcases r.toPairRoot.shell_cases h with he|he|he|he
    · exact ((r.off _).mp hi).2 he
    · exact ((r.off _).mp hi).1 he
    · exact hia he
    exact hib he
  intro hn
  have hs (j) (hj : j ∈ shell G x) : i ≠ j := fun e => hn (e.symm ▸ hj)
  exact ⟨(r.off _).mpr ⟨hs _ r.leaf.shell,hs _ (shell_center _ _)⟩,
    hs _ r.toPairRoot.in_shell,hs _ r.toPairRoot.rev.in_shell⟩

private lemma Stand.outer (r : Stand G U u x a b) : fullPair a b (shell G x)ᶜ = U := by
  rw [← r.inner]
  exact fullPair.mk r.pin r.rev.pin

private lemma Stand.rail (r : Stand G U u x a b) (hm : ¬ HasK4Minor G)
    (hc : ∀ v ≠ u, Linked G ((univ.erase u).erase v))
    (hl : Linked G (shell G x)ᶜ)
    (ha : 2 ≤ (nbr G (shell G x)ᶜ a).card) (hb : 2 ≤ (nbr G (shell G x)ᶜ b).card) :
    Rail (noChord G a b) U a b := by
  let A := (shell G x)ᶜ
  have hp : Piece G A (shell G x)ᶜ := ⟨Finset.Subset.refl _,fun _ _ _ hj _ => hj⟩
  have hrun := r.toPairRoot.run hp hc
  have hk := noChord.inside G a b
  have hw : A.Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nbr G (shell G x)ᶜ a).card by omega)
    exact ⟨i,(mem_filter.mp hi).1⟩
  have ht := (hrun.test hw hl).1
  obtain ⟨z,hz,L,R,h⟩ := r.toPairRoot.divisor hp r.inner.symm r.pin r.rev.pin hk ht hm
    (noChord.missing _ _ _)
  refine ⟨?_,?_,?_,L,R,z,h⟩
  · rw [← r.outer]
    exact hrun.thick hk ha hb
  · intro v hv h₁ h₂ S hs hw'
    have hi : v ∈ (shell G x)ᶜ := by rw [← r.inner]; exact inner_iff.mpr ⟨hv,h₁,h₂⟩
    apply hrun.pure hk hi _ hw'
    rwa [r.outer]
  have h' := hk.bridge (show ReachesBoth G (innerPair U a b) a b by rwa [r.inner])
  obtain ⟨i,hi,he⟩ := h'.2.1
  obtain ⟨j,hj,he'⟩ := h'.2.2
  have h'' := (h'.1.insert_vertex hi he).insert_vertex (mem_insert_of_mem hj) he'
  rw [← fullPair.mk r.pin r.rev.pin]
  exact h''

private lemma PairRoot.transmit (r : PairRoot G u x a b) (h : Aligned G H σ U u x)
    (hf : Poles G H u x f) (ha : 2 ≤ (nbr G (shell G x)ᶜ a).card)
    (hb : 2 ≤ (nbr G (shell G x)ᶜ b).card) :
    2 ≤ (nbr H (shell H x)ᶜ (f a)).card := by
  have h₁ := total_neighbors H (shell H x) (f a)
  rw [← hf.1.degree r.in_shell] at h₁
  have h₂ := total_neighbors G (shell G x) a
  have h₃ := total_neighbors G (shell G x) b
  have h₄ := r.side_degree
  have h₅ := r.either_degree h hf
  omega

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private def Robust (G : SimpleGraph V) (u : V) :=
  ∀ v ≠ u, Linked G ((univ.erase u).erase v)

private lemma Aligned.robust (h : Aligned G H σ U u x) (hc : Robust G u) :
    Robust H u := by
  obtain ⟨f,he,hf⟩ := h.deck.2 u
  rw [h.at_u] at he
  have hh : Moves G (univ.erase u) H (univ.erase u) f := by
    constructor
    · intro i
      simp only [mem_erase,mem_univ,and_true]
      exact ⟨fun hi e => hi (f.injective (e.trans he.symm)),fun hi e => hi (by rw [e,he])⟩
    exact fun _ hi _ hj => hf _ (mem_univ _) (mem_erase.mp hi).1 _ (mem_univ _) (mem_erase.mp hj).1
  intro v hv
  have hn : f.symm v ≠ u := fun e => hv ((f.symm_apply_eq.mp e).trans he)
  exact (hh.erase (f.apply_symm_apply v)).linked_part (hc _ hn)

private lemma PairRoot.partner (r : PairRoot G u x a b) (h : Aligned G H σ U u x)
    (hf : Poles G H u x f) : PairRoot H u x (f a) (f b) := by
  have hv := f.injective.ne r.ne
  have hsub : ({f a,f b} : Finset V) ⊆ pins H u x :=
    insert_subset (hf.pin r.left) (singleton_subset_iff.mpr (hf.pin r.rev.left))
  exact ⟨h.leaf',hv,(eq_of_subset_of_card_le hsub
    (by rw [card_pair hv,h.leaf'.pins_card (h.disc.symm.trans r.degree)])).symm⟩

private lemma Aligned.heavy (h : Aligned G H σ U u x) (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (r : PairRoot G u x a b) (hc : Robust G u)
    (ha : 2 ≤ (nbr G (shell G x)ᶜ a).card) (hb : 2 ≤ (nbr G (shell G x)ᶜ b).card) :
    Nonempty (G ≃g H) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nbr G (shell G x)ᶜ a).card by omega)
  obtain ⟨f,hf⟩ := h.full_star ⟨_,(mem_filter.mp hi).1⟩
  have s := r.partner h hf
  have r' : Stand G U u x a b := ⟨r,h.part⟩
  have s' : Stand H U u x (f a) (f b) := ⟨s,h.part⟩
  have he := hf.1.adj _ r.in_shell _ r.rev.in_shell
  have hk := noChord.inside G a b
  have hj := noChord.inside H (f a) (f b)
  have hh := iff_of_false (noChord.missing G a b) (noChord.missing H (f a) (f b))
  have hs := h.survey r s hk hj (fun _ _ he => he.1) hh he
  have ht := h.flip.survey s r hj hk (fun _ _ he => he.1) hh.symm he.symm
  by_contra hn
  have hl := h.remains hm hc r.degree hn
  have hc' := h.robust hc
  have hl' := h.flip.remains hm' hc' s.degree (fun ⟨e⟩ => hn ⟨e.symm⟩)
  have h₁ := r'.rail hm hc hl ha hb
  have h₂ := s'.rail hm' hc' hl' (r.transmit h hf ha hb) (r.rev.transmit h hf hb ha)
  exact hn (r'.up s' hk hj he (h₁.recover h₂ hs ht rfl))

/-- Unique leaf on a two-connected core, with two neighbors of the support
in the core. Each of these two neighbors has at least two neighbors outside
the closed neighborhood of the support. -/
theorem heavy_pair_reconstruction (hn : 5 ≤ Fintype.card V)
    (hd : SameDeck G H) (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (hu : (G.neighborSet u).ncard = 1) (hx : G.Adj u x)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (ht : (G.neighborSet x).ncard = 3)
    (hc : ∀ v ≠ u, (G.induce {i | i ≠ u ∧ i ≠ v}).Connected)
    (hs : ∀ a ≠ u, G.Adj x a →
      2 ≤ (univ.filter fun j => j ≠ x ∧ ¬ G.Adj x j ∧ G.Adj a j).card) :
    Nonempty (G ≃g H) := by
  obtain ⟨_,h⟩ := match_deck (by omega) hd
  obtain ⟨z,hz⟩ := exists_parent hu
  have he := (hz x).mp hx
  subst z
  obtain ⟨_,_,⟨e⟩,ha⟩ := h.pin_support hz hmin
  obtain ⟨a,b,hab,hp⟩ := card_eq_two.mp (hz.pins_card ht)
  have r : PairRoot G u x a b := ⟨hz,hab,hp⟩
  have hc' : Robust G u := by
    intro v hv
    apply connected_linked
    have h₁ := hc v hv
    rwa [outside_connected] at h₁
  have h₁ (i) (hi : i ∈ pins G u x) : 2 ≤ (nbr G (shell G x)ᶜ i).card := by
    refine (hs _ (pins_mem.mp hi).1 (pins_mem.mp hi).2).trans (card_le_card ?_)
    intro j hj
    obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_compl.mpr (fun he =>
      (shell_mem.mp he).elim h₁ h₂),h₃⟩
  obtain ⟨k⟩ := ha.heavy hm (fun h => hm' (b1_minor_of_embedding e.toEmbedding h))
    r hc' (h₁ _ r.left) (h₁ _ r.rev.left)
  exact ⟨k.trans e⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w : V}

/-- A copy through the support with the distinguished leaf kept fixed. -/
private def Mark (K : SimpleGraph V) (S : Finset V) (G : SimpleGraph V) (u x i : V) :=
  fun f : V ≃ V => CopyPart K S G f ∧ f u = u ∧ f i = x

private def NextMark (K : SimpleGraph V) (S : Finset V) (G : SimpleGraph V) (u x i a j : V) :=
  fun f : V ≃ V => Mark K S G u x i f ∧ f j = a

private def Extra (K : SimpleGraph V) (S : Finset V) (G : SimpleGraph V) (u x i j v : V) :=
  fun f : V ≃ V => Mark K S G u x i f ∧ G.Adj (f j) (f v)

private def TwoTips (K : SimpleGraph V) (S : Finset V) (G : SimpleGraph V) (u i j v : V) :=
  fun f : V ≃ V => CopyPart K S G f ∧ G.Adj (f u) (f i) ∧ G.Adj (f v) (f j)

private lemma CopyPart.avoids (h : CopyPart K S G f) (ht : Thick K S) (hu : LeafAt G u x) :
    Omit S u f := by
  intro i hi he
  have hh := h.image.degree hi
  rw [he] at hh
  have h₁ := (ht _ hi).trans (hh.le.trans
    (card_le_card (nbr_le _ _ (subset_univ _))))
  rw [nbr_all,hu.deg] at h₁
  omega

private lemma Aligned.at_mark (h : Aligned G H σ U u x) (ht : Thick K S) (hi : i ∈ S)
    (hn : insert u S ≠ univ) :
    tally (Mark K S G u x i) = tally (Mark K S H u x i) := by
  let M (L : SimpleGraph V) := fun f : V ≃ V => CopyPart K S L f ∧ L.Adj (f u) (f i)
  have eq (L : SimpleGraph V) (hl : LeafAt L u x) :
      Mark K S L u x i = pointed (M L) u u := by
    funext f
    apply propext
    constructor
    · rintro ⟨hf,hfu,hfi⟩
      exact ⟨⟨hf,by rw [hfu,hfi]; exact hl.edge⟩,hfu⟩
    rintro ⟨⟨hf,he⟩,hfu⟩
    rw [hfu,hl] at he
    exact ⟨hf,hfu,he⟩
  have hs (L : SimpleGraph V) (hl : LeafAt L u x) : Sees (M L) (insert u S) u u := by
    intro f hf k hk he
    rcases mem_insert.mp hk with e|hk
    · exact e ▸ he
    exact (hf.1.avoids ht hl _ hk he).elim
  have h₁ : ∀ f g, Concord G H (insert u S) f g → (M G f ↔ M H g) := by
    intro f g he
    exact and_congr (copy_iff K (he.sub (subset_insert _ _)))
      (he _ (mem_insert_self _ _) _ (mem_insert_of_mem hi))
  rw [eq _ h.leaf,eq _ h.leaf']
  have hh := h.deck.point hn (mem_insert_self _ _) (u := u) h₁ (hs _ h.leaf)
    (by rw [h.at_u]; exact hs _ h.leaf')
  rwa [h.at_u] at hh

private lemma twoTips_count (hl : LeafAt G u x) (ht : Thick K S)
    (hv : v ≠ u) :
    tally (TwoTips K S G u i j v) =
      tally (Extra K S G u x i j v) +
      tally (fun f => TwoTips K S G u i j v f ∧ f v = u) +
      tally (fun f => TwoTips K S G u i j v f ∧ Omit (insert v (insert u S)) u f) := by
  unfold tally
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  have h₁ : Extra K S G u x i j v f ↔ TwoTips K S G u i j v f ∧ f u = u := by
    constructor
    · rintro ⟨⟨hf,hfu,hfi⟩,he⟩
      exact ⟨⟨hf,by rw [hfu,hfi]; exact hl.edge,he.symm⟩,hfu⟩
    rintro ⟨⟨hf,he,hj⟩,hfu⟩
    rw [hfu,hl] at he
    exact ⟨⟨hf,hfu,he⟩,hj.symm⟩
  by_cases hh : TwoTips K S G u i j v f
  swap
  · simp [h₁,hh]
  have h₂ : Omit (insert v (insert u S)) u f ↔ f v ≠ u ∧ f u ≠ u := by
    simp only [Omit,forall_mem_insert]
    exact and_congr Iff.rfl (and_iff_left (hh.1.avoids ht hl))
  by_cases he : f v = u
  · have he' : f u ≠ u := fun h' => hv (f.injective (he.trans h'.symm))
    simp [h₁,hh,h₂,he,he']
  by_cases he' : f u = u <;> simp [h₁,hh,h₂,he,he']

private lemma twoTips_second (hl : LeafAt G u x) (hi : i ∈ S) (hj : j ∈ S)
    (hu : u ∉ S) (hv : v ∉ S) :
    tally (fun f => TwoTips K S G u i j v f ∧ f v = u) =
      tally (Extra K S G u x j i v) := by
  let E : (V ≃ V) ≃ (V ≃ V) := ⟨fun f => (Equiv.swap u v).trans f,
    fun f => (Equiv.swap u v).trans f,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro f
  have he (k) (hk : k ∈ S) : E f k = f k :=
    congrArg f (Equiv.swap_apply_of_ne_of_ne (show k ≠ u from fun h => hu (h ▸ hk))
      (show k ≠ v from fun h => hv (h ▸ hk)))
  have hh : CopyPart K S G (E f) ↔ CopyPart K S G f := by
    refine copy_iff K ?_
    intro k hk l hl
    rw [he _ hk,he _ hl]
  have h₁ : E f u = f v := congrArg f (Equiv.swap_apply_left _ _)
  have h₂ : E f v = f u := congrArg f (Equiv.swap_apply_right _ _)
  unfold Extra Mark TwoTips
  rw [hh,h₁,h₂,he _ hi,he _ hj]
  constructor
  · rintro ⟨⟨hf,ha,hb⟩,he⟩
    rw [he,hl] at hb
    exact ⟨⟨hf,he,hb⟩,ha.symm⟩
  rintro ⟨⟨hf,he,hb⟩,ha⟩
  exact ⟨⟨hf,ha.symm,by rw [he,hb]; exact hl.edge⟩,he⟩

private lemma Aligned.extra_sum (h : Aligned G H σ U u x) (ht : Thick K S)
    (hi : i ∈ S) (hj : j ∈ S) (hu : u ∉ S) (hv : v ∉ insert u S)
    (hne : insert v (insert u S) ≠ univ) :
    tally (Extra K S G u x i j v) + tally (Extra K S G u x j i v) =
    tally (Extra K S H u x i j v) + tally (Extra K S H u x j i v) := by
  have h₁ : ∀ f g, Concord G H (insert v (insert u S)) f g →
      (TwoTips K S G u i j v f ↔ TwoTips K S H u i j v g) := by
    intro f g he
    have hs : S ⊆ insert v (insert u S) := (subset_insert _ _).trans (subset_insert _ _)
    exact and_congr (copy_iff K (he.sub hs)) (and_congr
      (he _ (mem_insert_of_mem (mem_insert_self _ _)) _ (hs hi))
      (he _ (mem_insert_self _ _) _ (hs hj)))
  have hh := h.deck.raw hne h₁
  have hv' := not_or.mp (mt mem_insert.mpr hv)
  rw [twoTips_count h.leaf ht hv'.1,twoTips_count h.leaf' ht hv'.1,
    twoTips_second h.leaf hi hj hu hv'.2,twoTips_second h.leaf' hi hj hu hv'.2,
    h.deck.avoiding _ u h₁,h.at_u] at hh
  exact Nat.add_right_cancel hh

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w : V}

private lemma Mark.options (h : Mark K S G u x i f) (r : PairRoot G u x a b)
    (ht : Thick K S) (hi : i ∈ S) (hj : j ∈ S) (he : K.Adj i j) : f j = a ∨ f j = b := by
  have h₁ : f j ∈ pins G u x :=
    pins_mem.mpr ⟨h.1.avoids ht r.leaf _ hj,h.2.2 ▸ (h.1 _ hi _ hj).mp he⟩
  rwa [r.pins_eq,mem_insert,mem_singleton] at h₁

private lemma Mark.supply (h : Mark K S G u x i f) (r : LeafAt G u x) (_hi : i ∈ S)
    (hj : j ∈ S) (he : K.Adj i j) :
    (∑ v ∈ (insert u S)ᶜ, if G.Adj (f j) (f v) then 1 else (0 : ℕ)) +
      (nbr K S j).card = (G.neighborSet (f j)).ncard := by
  have heq : ((insert u S)ᶜ.filter (fun v => G.Adj (f j) (f v))).card =
      (nbr G (S.image f)ᶜ (f j)).card := by
    apply card_equiv f
    intro v
    simp only [nbr,mem_filter,mem_compl,mem_insert,image_test]
    have hne : G.Adj (f j) (f v) → v ≠ u := by
      intro ha hh
      rw [hh,h.2.1] at ha
      exact he.ne (f.injective (h.2.2.trans ((r _).mp ha.symm).symm))
    tauto
  have ht := total_neighbors G (S.image f) (f j)
  rw [← h.1.image.degree hj,← heq] at ht
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,add_comm]
  exact ht

private def Oriented (K : SimpleGraph V) (S : Finset V) (G H : SimpleGraph V) (u x a c i j : V) :=
  tally (NextMark K S G u x i a j) = tally (NextMark K S H u x i c j)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w : V}

private lemma Mark.limits (h : Mark K S G u x i f) (r : PairRoot G u x a b) (ht : Thick K S)
    (hi : i ∈ S) : (nbr K S i).card ≤ 2 := by
  have hs : (nbr K S i).image f ⊆ pins G u x := by
    intro j hj
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj'
    exact pins_mem.mpr ⟨h.1.avoids ht r.leaf _ hj,h.2.2 ▸ (h.1 _ hi _ hj).mp he⟩
  have h₁ := card_le_card hs
  rwa [card_image_of_injective _ f.injective,r.leaf.pins_card r.degree] at h₁

private lemma PairRoot.empty_mark (r : PairRoot G u x a b) (ht : Thick K S)
    (hi : i ∈ S) (h₁ : 2 < (nbr K S i).card) (j : V) :
    tally (NextMark K S G u x i a j) = 0 :=
  sum_eq_zero fun _ _ => if_neg fun h => h₁.not_ge (h.1.limits r ht hi)

private lemma PairRoot.two_marks (r : PairRoot G u x a b) (ht : Thick K S)
    (hi : i ∈ S) (hj : j ∈ S) (hv : v ∈ S) (he : K.Adj i j)
    (he' : K.Adj i v) (hne : j ≠ v) :
    tally (Mark K S G u x i) =
      tally (NextMark K S G u x i a j) + tally (NextMark K S G u x i a v) := by
  unfold tally NextMark
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : Mark K S G u x i f
  swap
  · simp [h]
  have hh : f v = a ↔ f j ≠ a := by
    refine ⟨fun h₁ h₂ => hne (f.injective (h₂.trans h₁.symm)),fun h₁ => ?_⟩
    have hj' := (h.options r ht hi hj he).resolve_left h₁
    exact (h.options r ht hi hv he').resolve_right fun h₂ => hne (f.injective (hj'.trans h₂.symm))
  by_cases ha : f j = a <;> simp [h,hh,ha]

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w : V}

private lemma Stand.thick_mark (r : Stand G U u x a b) (hs : P ⊆ U) (hp : SafePair G P a b)
    (hl : Linked G P) : Thick G (insert x P) := by
  have edge (i j : V) (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j) (he : G.Adj x i) :
      2 ≤ (nbr G (insert x P) i).card := by
    obtain ⟨v,hv,w,hw,_,he'⟩ := hl.out (singleton_subset_iff.mpr hi)
      (mem_singleton_self _) hj (fun h => hne (mem_singleton.mp h).symm)
    exact at_least_two (mem_insert_self _ _) (mem_insert_of_mem hw)
      ((r.off _).mp (hs hw)).2.symm he.symm (mem_singleton.mp hv ▸ he')
  intro i hi
  rcases mem_insert.mp hi with e|hi
  · rw [e]
    exact at_least_two (mem_insert_of_mem hp.1) (mem_insert_of_mem hp.2.1) r.ne
      r.toPairRoot.edge r.toPairRoot.rev.edge
  by_cases ha : i = a
  · rw [ha]; exact edge _ _ hp.1 hp.2.1 r.ne r.toPairRoot.edge
  by_cases hb : i = b
  · rw [hb]; exact edge _ _ hp.2.1 hp.1 r.ne.symm r.toPairRoot.rev.edge
  exact (hp.2.2 _ hi ha hb).trans (card_le_card (nbr_le _ _ (subset_insert _ _)))

private lemma Stand.high_or_path (r : Stand G U u x a b) (hs : P ⊆ U)
    (hp : SafePair G P a b) (hl : Linked G P) :
    Route G P P a b ∨ ∃ w ∈ insert x P, 2 < (nbr G (insert x P) w).card := by
  obtain ⟨Q,q⟩ := choose_route hl hp.1 hp.2.1
  by_cases he : Q = P
  · subst Q; exact .inl q
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ P, j ∉ Q := by
    by_contra! hh
    exact he (Finset.Subset.antisymm q.sub hh)
  obtain ⟨v,hv,w,hw,hw',he⟩ := hl.out q.sub q.safe.1 hj hj'
  have hn := r.thick_mark (q.sub.trans hs) q.safe q.path.1 _ (mem_insert_of_mem hv)
  refine .inr ⟨v,mem_insert_of_mem (q.sub hv),lt_of_le_of_lt hn (card_lt_card ?_)⟩
  refine ⟨nbr_le _ _ (insert_subset_insert _ q.sub),fun hh => ?_⟩
  have hh' := (mem_filter.mp (hh (mem_filter.mpr ⟨mem_insert_of_mem hw,he⟩))).1
  exact hw' ((mem_insert.mp hh').resolve_left ((r.off _).mp (hs hw)).2)

private lemma Stand.seen (r : Stand G U u x a b) (s : Stand H U u x c d)
    (hs : P ⊆ U) (_ha : a ∈ P) (hb : b ∈ P) :
    NextMark G (insert x P) H u x x c a = nail (Passage G P H U a b c d) u x u x := by
  funext f
  apply propext
  constructor
  · rintro ⟨⟨hf,hfu,hfx⟩,hfa⟩
    have ht (i) (hi : i ∈ P) : f i ∈ U :=
      (s.off _).mpr ⟨fun e => ((r.off _).mp (hs hi)).1 (f.injective (e.trans hfu.symm)),
        fun e => ((r.off _).mp (hs hi)).2 (f.injective (e.trans hfx.symm))⟩
    have he := (hf _ (mem_insert_self _ _) _ (mem_insert_of_mem hb)).mp r.toPairRoot.rev.edge
    rw [hfx,s.contact (ht _ hb)] at he
    exact ⟨⟨⟨fun _ hi _ hj => hf _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj),ht,hfa,
      he.resolve_left (fun h => r.ne (f.injective (hfa.trans h.symm)))⟩,hfu⟩,hfx⟩
  rintro ⟨⟨hf,hfu⟩,hfx⟩
  have ht := r.expand s hs (f := f) (.inl hf) hfu hfx
  exact ⟨⟨fun _ hi _ hj => ht _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj),hfu,hfx⟩,hf.left⟩

omit [Fintype V] in
private lemma pass_uses (G H : SimpleGraph V) (T : Finset V) (ha : a ∈ P) (hb : b ∈ P)
    (c d : V) : Uses P T (Passage G P H T a b c d) := by
  have step {f g : V ≃ V} (he : ∀ i ∈ P, f i = g i)
      (h : Passage G P H T a b c d f) : Passage G P H T a b c d g := by
    refine ⟨?_,fun i hi => (he i hi) ▸ h.sub i hi,
      (he _ ha).symm.trans h.left,(he _ hb).symm.trans h.right⟩
    intro i hi j hj
    rw [← he i hi,← he j hj]
    exact h.copy _ hi _ hj
  exact ⟨fun _ h => h.into (Finset.Subset.refl _),fun _ _ he =>
    ⟨step he,step fun _ hi => (he _ hi).symm⟩⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

/-- Comparison of all proper connected two-terminal patterns of
minimum degree at least two away from the terminals. -/
private def BothPoll (G : SimpleGraph V) (U : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) :=
  ∀ (K : SimpleGraph V) (S : Finset V) (i j : V), i ≠ j →
    S.card < U.card → SafePair K S i j → Linked K S →
    tally (Passage K S G U i j a b) = tally (Passage K S H T i j c d)

/-- The complementary measurements from one terminal, avoiding the other. -/
private def OnePoll (G : SimpleGraph V) (U : Finset V) (a : V)
    (H : SimpleGraph V) (T : Finset V) (c : V) :=
  ∀ (K : SimpleGraph V) (S : Finset V) (i : V), 1 < S.card →
    S.card ≤ U.card → SafePair K S i i → Linked K S →
    tally (Passage K S G U i i a a) = tally (Passage K S H T i i c c)

private structure Poll (G : SimpleGraph V) (U : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) : Prop where
  size : U.card = T.card
  chord : G.Adj a b ↔ H.Adj c d
  both : BothPoll G U a b H T c d
  left : OnePoll G (U.erase b) a H (T.erase d) c
  right : OnePoll G (U.erase a) b H (T.erase c) d

private lemma BothPoll.rev (h : BothPoll G U a b H T c d) : BothPoll G U b a H T d c := by
  have he (K : SimpleGraph V) (S : Finset V) (i j : V) (G : SimpleGraph V) (U : Finset V)
      (a b : V) : Passage K S G U i j a b = Passage K S G U j i b a := by
    funext f; exact propext ⟨Passage.rev,Passage.rev⟩
  intro K P i j hij hp hs hl
  rw [he,he K P i j H]
  exact h _ _ _ _ hij.symm hp hs.rev hl

private lemma Poll.rev (h : Poll G U a b H T c d) : Poll G U b a H T d c :=
  ⟨h.size,by rw [G.adj_comm,H.adj_comm,h.chord],h.both.rev,h.right,h.left⟩

private lemma OnePoll.symm (h : OnePoll G U a H T c) (he : U.card = T.card) :
    OnePoll H T c G U a :=
  fun _ _ _ hn hp hs hl => (h _ _ _ hn (hp.trans he.ge) hs hl).symm

private lemma Poll.symm (h : Poll G U a b H T c d) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ T) (hd : d ∈ T) :
    Poll H T c d G U a b :=
  ⟨h.size.symm,h.chord.symm,
    fun _ _ _ _ hij hp hs hl => (h.both _ _ _ _ hij (lt_of_lt_of_eq hp h.size.symm) hs hl).symm,
    h.left.symm (by rw [card_erase_of_mem hb,card_erase_of_mem hd,h.size]),
    h.right.symm (by rw [card_erase_of_mem ha,card_erase_of_mem hc,h.size])⟩

omit [Fintype V] in
private lemma Passage.before_map (h : Passage G P H T a b c d f)
    (he : Moves K S G P e) (hl : e i = a) (hr : e j = b) :
    Passage K S H T i j c d (e.trans f) :=
  ⟨fun _ hi _ hj => (he.adj _ hi _ hj).trans
      (h.copy _ ((he.mem _).mp hi) _ ((he.mem _).mp hj)),
    fun _ hi => h.sub _ ((he.mem _).mp hi),
    (congrArg f hl).trans h.left,(congrArg f hr).trans h.right⟩

private lemma Moves.recount (he : Moves K S G P e) (hl : e i = a) (hr : e j = b)
    (H : SimpleGraph V) (T : Finset V) (c d : V) :
    tally (Passage G P H T a b c d) = tally (Passage K S H T i j c d) := by
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun f => e.trans f,fun f => e.symm.trans f,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro f
  refine ⟨fun h => h.before_map he hl hr,fun h => ?_⟩
  have hh : Passage G P H T a b c d (E.symm (E f)) := h.before_map he.inverse
    (e.symm_apply_eq.mpr hl.symm) (e.symm_apply_eq.mpr hr.symm)
  rwa [E.symm_apply_apply] at hh

omit [Fintype V] in
private lemma SafePair.across (h : SafePair K S i j) (he : Moves K S G P e)
    (hl : e i = a) (hr : e j = b) : SafePair G P a b := by
  refine ⟨hl ▸ (he.mem _).mp h.1,hr ▸ (he.mem _).mp h.2.1,?_⟩
  intro v hv h₁ h₂
  obtain ⟨v,rfl⟩ := e.surjective v
  have hv' := (he.mem _).mpr hv
  rw [← he.degree hv']
  exact h.2.2 _ hv' (fun h => h₁ (h.symm ▸ hl)) (fun h => h₂ (h.symm ▸ hr))

private lemma count_internal (ht : SafePair K S i j) (hl : Linked K S)
    (h : ∀ P ⊆ U, P.card = S.card → SafePair G P a b → Linked G P →
      tally (Passage G P G U a b a b) = tally (Passage G P H T a b c d))
    (hp : 0 < tally (Passage K S G U i j a b)) :
    tally (Passage K S G U i j a b) = tally (Passage K S H T i j c d) := by
  obtain ⟨f,hf⟩ := count_pos hp
  have he := hf.copy.image
  rw [← he.recount hf.left hf.right,← he.recount hf.left hf.right H]
  exact h _ (hf.into (Finset.Subset.refl _)) (card_image_of_injective _ f.injective)
    (ht.across he hf.left hf.right) (he.linked_part hl)

private lemma count_both (ht : SafePair K S i j) (hl : Linked K S)
    (h : ∀ P ⊆ U, P.card = S.card → SafePair G P a b → Linked G P →
      tally (Passage G P G U a b a b) = tally (Passage G P H T a b c d))
    (h' : ∀ P ⊆ T, P.card = S.card → SafePair H P c d → Linked H P →
      tally (Passage H P H T c d c d) = tally (Passage H P G U c d a b)) :
    tally (Passage K S G U i j a b) = tally (Passage K S H T i j c d) := by
  by_cases he : 0 < tally (Passage K S G U i j a b)
  · exact count_internal ht hl h he
  by_cases he' : 0 < tally (Passage K S H T i j c d)
  · exact (count_internal ht hl h' he').symm
  omega

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {X Y : Finset V}

/-- Graph between two terminals. Each nonempty set of interior vertices
has two distinct neighbors outside the set. -/
private structure Network (G : SimpleGraph V) (U : Finset V) (a b : V) : Prop where
  start : a ∈ U
  finish : b ∈ U
  run : Run G (innerPair U a b) a b
  ext : OutsideLink G (innerPair U a b) a b

private lemma Network.ne (r : Network G U a b) : a ≠ b := r.run.ne

private lemma Network.rev (r : Network G U a b) : Network G U b a := by
  refine ⟨r.finish,r.start,by rw [inner_symm]; exact r.run.rev,?_⟩
  rw [inner_symm]
  obtain ⟨E,hl,ha,hb,hd,i,hi,he⟩ := r.ext
  obtain ⟨P,hP,p⟩ := linked_minimal (hl.insert_vertex hi he) (mem_insert_of_mem ha) (mem_insert_self _ _)
  obtain ⟨j,hj,hj'⟩ := p.tail r.ne
  refine ⟨P.erase a,hj.1,hj.2.2.1,notMem_erase _ _,?_,j,hj.2.1,
    ((hj' _ hj.2.1).mpr rfl).symm⟩
  exact (disjoint_insert_left.mpr ⟨r.run.right,hd⟩).mono_left ((erase_subset _ _).trans hP)

/-- One terminal has a unique neighbor other than the opposite terminal. -/
private structure Exit (G : SimpleGraph V) (U : Finset V) (a b v : V) : Prop where
  net : Network G U a b
  sole : Sole G (innerPair U a b) a v

private lemma Exit.inside (r : Exit G U a b v) : v ∈ U.erase a :=
  mem_erase.mpr ⟨(inner_iff.mp r.sole.1).2.1,(inner_iff.mp r.sole.1).1⟩

private lemma Exit.ne (r : Exit G U a b v) : v ≠ b := (inner_iff.mp r.sole.1).2.2

private lemma Exit.off (r : Exit G U a b v) (hi : i ∈ U.erase a) :
    G.Adj a i ↔ i = v ∨ i = b ∧ G.Adj a b := by
  by_cases h : i = b
  · rw [h,or_iff_right r.ne.symm,and_iff_right rfl]
  rw [G.adj_comm,r.sole.2 _ (inner_iff.mpr ⟨(mem_erase.mp hi).2,(mem_erase.mp hi).1,h⟩)]
  simp [h]

private lemma Exit.drop (r : Exit G U a b v) : Network G (U.erase a) v b := by
  let A := innerPair U a b
  let B := innerPair (U.erase a) v b
  have hb : b ∈ U.erase a := mem_erase.mpr ⟨r.net.ne.symm,r.net.finish⟩
  have hs : B ⊆ A := by
    intro i hi
    obtain ⟨hi,_,h₂⟩ := inner_iff.mp hi
    exact inner_iff.mpr ⟨(mem_erase.mp hi).2,(mem_erase.mp hi).1,h₂⟩
  have h₁ := fullPair.mk r.inside hb
  refine ⟨r.inside,hb,⟨r.ne,fun h => (inner_iff.mp h).2.1 rfl,
    fun h => (inner_iff.mp h).2.2 rfl,?_⟩,?_⟩
  · rw [h₁]
    intro S hS hne z hz hz'
    have h₀ := r.net.run.out S (hS.trans hs) hne z
    rw [fullPair.mk r.net.start r.net.finish] at h₀
    obtain ⟨i,hi,j,hj,hj',hj'',he⟩ := h₀ (mem_erase.mp hz).2 hz'
    have hja : j ≠ a := fun ha =>
      (inner_iff.mp (hS hi)).2.1 ((r.sole.2 _ (hs (hS hi))).mp (ha ▸ he))
    exact ⟨_,hi,_,mem_erase.mpr ⟨hja,hj⟩,hj',hj'',he⟩
  obtain ⟨E,hl,ha,hb',hd,hb''⟩ := r.net.ext
  refine ⟨insert v E,hl.insert_vertex ha r.sole.edge.symm,mem_insert_self _ _,
    fun h => hb' ((mem_insert.mp h).resolve_left r.ne.symm),
    disjoint_insert_left.mpr ⟨fun h => (inner_iff.mp h).2.1 rfl,hd.mono_right hs⟩,?_⟩
  obtain ⟨i,hi,he⟩ := hb''
  exact ⟨i,mem_insert_of_mem hi,he⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

omit [Fintype V] in
private lemma Passage.out (h : Passage G P H T a b c d f) (hs : S ⊆ P)
    (hi : i ∉ S) (he : f i = j) : ∀ k ∈ S, f k ∈ T.erase j :=
  fun _ hk => mem_erase.mpr
    ⟨fun h' => hi ((f.injective (h'.trans he.symm)) ▸ hk),h.sub _ (hs hk)⟩

omit [Fintype V] in
private lemma Exit.through (r : Exit G U a b v) (s : Exit H T c d w)
    (he : G.Adj a b ↔ H.Adj c d) (hs : P ⊆ U.erase a) (hv : v ∈ P) :
    Passage G (insert a P) H T a b c d =
      fun f => Passage G P H (T.erase c) v b w d f ∧ f a = c := by
  have ha : a ∉ P := fun h => (mem_erase.mp (hs h)).1 rfl
  funext f
  apply propext
  constructor
  · intro h
    have ht := h.out (subset_insert _ P) ha h.left
    have hv' := (h.copy _ (mem_insert_self _ _) _ (mem_insert_of_mem hv)).mp r.sole.edge.symm
    rw [h.left,s.off (ht v hv)] at hv'
    exact ⟨⟨(h.part (subset_insert _ P)).copy,ht,hv'.resolve_right
      (fun hh => r.ne (f.injective (hh.1.trans h.right.symm))),h.right⟩,h.left⟩
  rintro ⟨h,hc⟩
  refine ⟨h.copy.add_tip ?_,?_,hc,h.right⟩
  · intro i hi
    rw [hc,r.off (hs hi),s.off (h.sub _ hi),he,← h.left,← h.right,
      f.injective.eq_iff,f.injective.eq_iff]
  intro i hi
  rcases mem_insert.mp hi with e|hi
  · rw [e,hc]; exact s.net.start
  exact (mem_erase.mp (h.sub _ hi)).2

private lemma Exit.ratio (r : Exit G U a b v) (s : Exit H T c d w)
    (he : G.Adj a b ↔ H.Adj c d) (hs : P ⊆ U.erase a) (hv : v ∈ P) (hb : b ∈ P) :
    tally (Passage G P H (T.erase c) v b w d) =
    Pᶜ.card * tally (Passage G (insert a P) H T a b c d) := by
  rw [r.through s he hs hv]
  exact (pass_uses _ _ _ hv hb w d).weight
    (fun h => (mem_erase.mp (hs h)).1 rfl) (notMem_erase _ _)

omit [Fintype V] in
private lemma Linked.add_edge_deg (hl : Linked G P) (hv : v ∈ P) (hb : b ∈ P)
    (hne : v ≠ b) (ha : a ∉ P) (he : G.Adj v a) :
    2 ≤ (nbr G (insert a P) v).card := by
  obtain ⟨i,hi,j,hj,_,hh⟩ := hl.out (singleton_subset_iff.mpr hv) (mem_singleton_self _)
    hb (fun h => hne (mem_singleton.mp h).symm)
  exact at_least_two (mem_insert_self _ _) (mem_insert_of_mem hj) (fun e => ha (e.symm ▸ hj))
    he (mem_singleton.mp hi ▸ hh)

omit [Fintype V] in
private lemma Exit.wider (r : Exit G U a b v) (hs : P ⊆ U.erase a)
    (ht : SafePair G P v b) (hl : Linked G P) : SafePair G (insert a P) a b := by
  refine ⟨mem_insert_self _ _,mem_insert_of_mem ht.2.1,?_⟩
  intro i hi ha hb
  by_cases he : i = v
  · rw [he]
    exact hl.add_edge_deg ht.1 ht.2.1 r.ne (fun h => (mem_erase.mp (hs h)).1 rfl) r.sole.edge
  exact (ht.2.2 _ ((mem_insert.mp hi).resolve_left ha) he hb).trans
    (card_le_card (nbr_le _ _ (subset_insert _ _)))

private lemma Poll.peel_pair (h : Poll G U a b H T c d)
    (r : Exit G U a b v) (s : Exit H T c d w)
    (hp : P ⊆ U.erase a) (hp' : P.card < (U.erase a).card)
    (ht : SafePair G P v b) (hl : Linked G P) :
    tally (Passage G P G (U.erase a) v b v b) = tally (Passage G P H (T.erase c) v b w d) := by
  have hcard : (insert a P).card < U.card := by
    rw [card_insert_of_notMem (show a ∉ P from fun ha => (mem_erase.mp (hp ha)).1 rfl),
      ← card_erase_add_one r.net.start]
    exact Nat.add_lt_add_right hp' _
  rw [r.ratio r Iff.rfl hp ht.1 ht.2.1,r.ratio s h.chord hp ht.1 ht.2.1,
    h.both _ _ a b r.net.ne hcard (r.wider hp ht hl) (hl.insert_vertex ht.1 r.sole.edge)]

private lemma Poll.peel_both (h : Poll G U a b H T c d)
    (r : Exit G U a b v) (s : Exit H T c d w) :
    BothPoll G (U.erase a) v b H (T.erase c) w d := by
  intro K S i j _ hS ht hl
  have h' := h.symm r.net.start r.net.finish s.net.start s.net.finish
  have he : (T.erase c).card = (U.erase a).card := by
    rw [card_erase_of_mem s.net.start,card_erase_of_mem r.net.start,h.size]
  exact count_both ht hl (fun _ hp he => h.peel_pair r s hp (he.symm ▸ hS))
    (fun _ hp he' => h'.peel_pair s r hp (by rw [he,he']; exact hS))

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma count_avoiding_vertex (K G : SimpleGraph V) (S U : Finset V) (i b v : V) :
    tally (Passage K S G U i i b b) =
    tally (Passage K S G (U.erase v) i i b b) +
      ∑ j ∈ S, tally (Passage K S G U j i v b) := by
  have he : ∀ (f : V ≃ V) (j : V),
      Passage K S G U j i v b f ↔ j = f.symm v ∧ Passage K S G U i i b b f := by
    intro f j
    exact ⟨fun h => ⟨f.eq_symm_apply.mpr h.left,h.copy,h.sub,h.right,h.right⟩,
      fun h => ⟨h.2.copy,h.2.sub,f.eq_symm_apply.mp h.1,h.2.right⟩⟩
  unfold tally
  rw [sum_comm (s := S),← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  have hh : Passage K S G (U.erase v) i i b b f ↔
      f.symm v ∉ S ∧ Passage K S G U i i b b f := by
    constructor
    · intro h
      exact ⟨fun hh => (mem_erase.mp (h.sub _ hh)).1 (f.apply_symm_apply _),h.copy,
        fun _ hi => (mem_erase.mp (h.sub _ hi)).2,h.left,h.right⟩
    rintro ⟨hh,h⟩
    exact ⟨h.copy,h.out (Finset.Subset.refl _) hh (f.apply_symm_apply _),h.left,h.right⟩
  by_cases h : Passage K S G U i i b b f
  · by_cases hv : f.symm v ∈ S <;> simp [he,hh,h,hv]
  simp [he,hh,h]

private lemma BothPoll.avoid (h : BothPoll G U v b H T w d) (h' : OnePoll G U b H T d)
    (hv : v ∈ U) (hv' : v ≠ b) (hw' : w ≠ d) :
    OnePoll G (U.erase v) b H (T.erase w) d := by
  intro K S i hn hs ht hl
  have hh : S.card < U.card := lt_of_le_of_lt hs (card_erase_lt_of_mem hv)
  have eq := h' _ _ _ hn hh.le ht hl
  have he : ∑ j ∈ S, tally (Passage K S G U j i v b) =
      ∑ j ∈ S, tally (Passage K S H T j i w d) := by
    refine sum_congr rfl fun j hj => ?_
    by_cases hij : j = i
    · subst j
      have he (G : SimpleGraph V) (U : Finset V) (v b : V) (hne : v ≠ b) :
          tally (Passage K S G U i i v b) = 0 :=
        sum_eq_zero fun _ _ => if_neg fun h => hne (h.left.symm.trans h.right)
      rw [he _ _ _ _ hv',he _ _ _ _ hw']
    exact h _ _ _ _ hij hh ⟨hj,ht.1,fun _ h₁ _ h₂ => ht.2.2 _ h₁ h₂ h₂⟩ hl
  rw [count_avoiding_vertex _ G _ U i b v,count_avoiding_vertex _ H _ T i d w,he] at eq
  exact Nat.add_right_cancel eq

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

omit [Fintype V] in
private lemma Exit.alone (r : Exit G U a b v) (hi : i ∈ (U.erase b).erase a) :
    G.Adj a i ↔ i = v := by
  rw [G.adj_comm,r.sole.2]
  obtain ⟨hi,hi'⟩ := mem_erase.mp hi
  exact inner_iff.mpr ⟨(mem_erase.mp hi').2,hi,(mem_erase.mp hi').1⟩

omit [Fintype V] in
private lemma Exit.in_one (r : Exit G U a b v) : a ∈ U.erase b := mem_erase.mpr ⟨r.net.ne,r.net.start⟩

private lemma Exit.one_ratio (r : Exit G U a b v) (s : Exit H T c d w)
    (hp : P ⊆ (U.erase b).erase a) (hv : v ∈ P) :
    tally (Passage G P H ((T.erase d).erase c) v v w w) =
    Pᶜ.card * tally (Passage G (insert a P) H (T.erase d) a a c c) := by
  have ha : a ∉ P := fun h => (mem_erase.mp (hp h)).1 rfl
  rw [(pass_uses _ _ _ hv hv w w).weight ha (notMem_erase _ _)]
  congr 2
  funext f
  apply propext
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨h.copy.add_tip ?_,?_,hc,hc⟩
    · intro i hi
      rw [hc,r.alone (hp hi),s.alone (h.sub _ hi),← h.left,f.injective.eq_iff]
    intro i hi
    rcases mem_insert.mp hi with e|hi
    · rw [e,hc]; exact s.in_one
    exact (mem_erase.mp (h.sub _ hi)).2
  intro h
  have ht := h.out (subset_insert _ P) ha h.left
  have hv' := (h.copy _ (mem_insert_self _ _) _ (mem_insert_of_mem hv)).mp r.sole.edge.symm
  rw [h.left,s.alone (ht _ hv)] at hv'
  exact ⟨⟨(h.part (subset_insert _ P)).copy,ht,hv',hv'⟩,h.left⟩

omit [Fintype V] in
private lemma SafePair.more (ht : SafePair G P v v) (hn : 1 < P.card)
    (hl : Linked G P) (ha : a ∉ P) (he : G.Adj v a) :
    SafePair G (insert a P) a a := by
  refine ⟨mem_insert_self _ _,mem_insert_self _ _,?_⟩
  intro i hi hi' _
  by_cases h : i = v
  · rw [h]
    obtain ⟨b,hb,hb'⟩ := exists_mem_ne hn v
    exact hl.add_edge_deg ht.1 hb hb'.symm ha he
  exact (ht.2.2 _ ((mem_insert.mp hi).resolve_left hi') h h).trans
    (card_le_card (nbr_le _ _ (subset_insert _ _)))

private lemma Poll.lone (h : Poll G U a b H T c d) (r : Exit G U a b v) (s : Exit H T c d w)
    (hp : P ⊆ (U.erase b).erase a) (hn : 1 < P.card)
    (ht : SafePair G P v v) (hl : Linked G P) :
    tally (Passage G P G ((U.erase b).erase a) v v v v) =
      tally (Passage G P H ((T.erase d).erase c) v v w w) := by
  have ha : a ∉ P := fun h => (mem_erase.mp (hp h)).1 rfl
  have hs := insert_subset r.in_one (hp.trans (erase_subset _ _))
  rw [r.one_ratio r hp ht.1,r.one_ratio s hp ht.1,
    h.left _ _ a (hn.trans_le (card_le_card (subset_insert _ _))) (card_le_card hs)
      (ht.more hn hl ha r.sole.edge) (hl.insert_vertex ht.1 r.sole.edge)]

private lemma Poll.peel_one (h : Poll G U a b H T c d) (r : Exit G U a b v) (s : Exit H T c d w) :
    OnePoll G ((U.erase a).erase b) v H ((T.erase c).erase d) w := by
  rw [erase_right_comm,erase_right_comm (s := T)]
  intro K S i hn _ ht hl
  have h' := h.symm r.net.start r.net.finish s.net.start s.net.finish
  exact count_both ht hl (fun _ hp he => h.lone r s hp (he.symm ▸ hn))
    (fun _ hp he => h'.lone s r hp (he.symm ▸ hn))

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

omit [Fintype V] in
private lemma Exit.last (s : Exit H T c d w) (h : (T.erase c).card ≤ 2) : H.Adj w d := by
  obtain ⟨i,hi,he⟩ := s.net.run.rev.left_door ⟨_,s.sole.1⟩
  obtain ⟨hi,h₁,h₂⟩ := inner_iff.mp hi
  have h₃ : T.erase c = {w,d} :=
    (eq_of_subset_of_card_le (insert_subset s.inside (singleton_subset_iff.mpr
      s.drop.finish)) (by rw [card_pair s.ne]; exact h)).symm
  have hh := mem_erase.mpr ⟨h₁,hi⟩
  rw [h₃,mem_insert,mem_singleton] at hh
  exact hh.resolve_right h₂ ▸ he

private lemma Exit.chord (r : Exit G U a b v) (s : Exit H T c d w)
    (h : BothPoll G (U.erase a) v b H (T.erase c) w d)
    (he : (U.erase a).card = (T.erase c).card) (ha : G.Adj v b) : H.Adj w d := by
  by_cases h₁ : 2 < (U.erase a).card
  swap
  · exact s.last (by omega)
  have ht : SafePair G {v,b} v b := by
    refine ⟨mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _),?_⟩
    intro i hi hv hb
    exact (hb (mem_singleton.mp ((mem_insert.mp hi).resolve_left hv))).elim
  have h₀ := h _ _ _ _ r.ne (by rw [card_pair r.ne]; exact h₁) ht (linked_pair ha)
  have hh := pass_positive (Passage.ident G v b (insert_subset r.inside
    (singleton_subset_iff.mpr r.drop.finish)))
  rw [h₀] at hh
  obtain ⟨f,hf⟩ := count_pos hh
  rw [← hf.left,← hf.right]
  exact (hf.copy _ ht.1 _ ht.2.1).mp ha

private lemma Poll.peel (h : Poll G U a b H T c d) (r : Exit G U a b v) (s : Exit H T c d w) :
    Poll G (U.erase a) v b H (T.erase c) w d := by
  have h' := h.symm r.net.start r.net.finish s.net.start s.net.finish
  have hs : (U.erase a).card = (T.erase c).card := by
    rw [card_erase_of_mem r.net.start,card_erase_of_mem s.net.start,h.size]
  have hp := h.peel_both r s
  exact ⟨hs,⟨r.chord s hp hs,s.chord r (h'.peel_both s r) hs.symm⟩,
    hp,h.peel_one r s,hp.avoid h.right r.inside r.ne s.ne⟩

private def OrderedIso (G : SimpleGraph V) (U : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) :=
  ∃ f, Moves G U H T f ∧ f a = c ∧ f b = d

omit [Fintype V] in
private lemma OrderedIso.rev (h : OrderedIso G U a b H T c d) : OrderedIso G U b a H T d c := by
  obtain ⟨f,hf,he,hg⟩ := h
  exact ⟨f,hf,hg,he⟩

omit [Fintype V] in
private lemma OrderedIso.symm (h : OrderedIso G U a b H T c d) : OrderedIso H T c d G U a b := by
  obtain ⟨f,hf,he,hg⟩ := h
  exact ⟨f.symm,hf.inverse,f.symm_apply_eq.mpr he.symm,f.symm_apply_eq.mpr hg.symm⟩

omit [Fintype V] in
private lemma Passage.onto (h : Passage G U H T a b c d f) (he : U.card = T.card) :
    OrderedIso G U a b H T c d := by
  have ht : U.image f = T := eq_of_subset_of_card_le (h.into (Finset.Subset.refl _))
    (by rw [card_image_of_injective _ f.injective,he])
  exact ⟨f,ht ▸ h.copy.image,h.left,h.right⟩

private lemma Exit.restore (r : Exit G U a b v) (s : Exit H T c d w)
    (he : G.Adj a b ↔ H.Adj c d) (hsize : U.card = T.card)
    (h : OrderedIso G (U.erase a) v b H (T.erase c) w d) :
    OrderedIso G U a b H T c d := by
  obtain ⟨f,hf,hv,hb⟩ := h
  have hp : Passage G (U.erase a) H (T.erase c) v b w d f :=
    ⟨hf.adj,fun _ hi => (hf.mem _).mp hi,hv,hb⟩
  obtain ⟨e,he'⟩ := (pass_uses G H _ r.inside r.drop.finish w d).put
    (notMem_erase a U) (notMem_erase c T) ⟨_,hp⟩
  have he'' := (congrFun (r.through s he (Finset.Subset.refl _) r.inside) e).mpr he'
  rw [insert_erase r.net.start] at he''
  exact he''.onto hsize

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

omit [Fintype V] in
private lemma Network.series (r : Network G U a b) (hm : ¬ HasK4Minor G)
    (hl : Linked G (innerPair U a b)) (ha : 2 ≤ (nbr G (innerPair U a b) a).card)
    (hb : 2 ≤ (nbr G (innerPair U a b) b).card) :
    Rail (noChord G a b) U a b := by
  let K := noChord G a b
  have hk := noChord.inside G a b
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nbr G (innerPair U a b) a).card by omega)
  have hw := (r.run.test ⟨i,(mem_filter.mp hi).1⟩ hl).1
  have he := fullPair.mk r.start r.finish
  have hh := r.run.thick hk ha hb
  rw [he] at hh
  refine ⟨hh,?_,?_,?_⟩
  · intro z hz h₁ h₂ S hs hne
    have hp := r.run.pure hk (inner_iff.mpr ⟨hz,h₁,h₂⟩) (S := S)
    rw [he] at hp
    exact hp hs hne
  · obtain ⟨hl,⟨i,hi,h₁⟩,j,hj,h₂⟩ := hk.bridge hw
    have h₃ := (hl.insert_vertex hi h₁).insert_vertex (mem_insert_of_mem hj) h₂
    change Linked K (fullPair a b (innerPair U a b)) at h₃
    rwa [he] at h₃
  obtain ⟨z,hz,hz'⟩ := outside_barrier hm r.run.right r.ext hw
  obtain ⟨hz,h₁,h₂⟩ := inner_iff.mp hz
  obtain ⟨L,R,k⟩ := (hk.separate (noChord.missing _ _ _) r.ne hz').split hz r.start r.finish
    h₁.symm h₂.symm
  exact ⟨_,_,_,k⟩

private lemma BothPoll.open_test (h : BothPoll G U a b H T c d) (hne : a ≠ b)
    (hp : P ⊂ U) (ht : SafePair G P a b) (hl : Linked G P) :
    ∃ f, Passage G P H T a b c d f := by
  have hh := pass_positive (Passage.ident G a b hp.1)
  rw [h _ _ _ _ hne (card_lt_card hp) ht hl] at hh
  exact count_pos hh

private lemma BothPoll.unchord (h : BothPoll G U a b H T c d) (hne : a ≠ b)
    (hk : K = noChord G a b) (hj : J = noChord H c d)
    (hp : P ⊂ U) (ht : SafePair K P a b) (hl : Linked K P) :
    ∃ f, Passage K P J T a b c d f := by
  subst K J
  have hs : SafePair G P a b := by
    refine ⟨ht.1,ht.2.1,fun i hi ha hb => (ht.2.2 i hi ha hb).trans (card_le_card ?_)⟩
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩
  have hl' : Linked G P := fun p i hi h₁ hs =>
    hl p i hi h₁ fun _ hu _ hv he => hs _ hu _ hv he.1
  obtain ⟨f,hf⟩ := h.open_test hne hp hs hl'
  exact ⟨f,(noChord.inside _ _ _).move (noChord.inside _ _ _) hf.left hf.right
    (iff_of_false (noChord.missing _ _ _) (noChord.missing _ _ _)) hf.copy,
    hf.sub,hf.left,hf.right⟩

private lemma BothPoll.trials (h : BothPoll G U a b H T c d) (r : Network G U a b)
    (k : Rail (noChord G a b) U a b) (p : Divide (noChord G a b) U L R a b z) :
    Trials (noChord G a b) U L R (noChord H c d) T a b c d := by
  intro P q
  obtain ⟨h₁,h₂⟩ := p.panel q k.thick
  obtain ⟨h₃,h₄⟩ := p.rev.panel q.rev k.thick
  exact ⟨h.unchord r.ne rfl rfl h₁ h₂ (q.path.1.join_at (p.start_side k.clean) q.safe.1 p.start),
    h.unchord r.ne rfl rfl h₃ h₄.rev
      (q.path.1.join_at (p.rev.start_side k.clean.rev) q.safe.2.1 p.finish)⟩

private lemma Poll.rails (h : Poll G U a b H T c d) (r : Network G U a b) (s : Network H T c d)
    (k : Rail (noChord G a b) U a b) (m : Rail (noChord H c d) T c d) :
    OrderedIso G U a b H T c d := by
  obtain ⟨L,R,z,p⟩ := k.cut
  obtain ⟨A,B,w,q⟩ := m.cut
  have h' := h.symm r.start r.finish s.start s.finish
  obtain ⟨f,hf,ha,hb⟩ := p.recover (p.start_side k.clean) (p.rev.start_side k.clean.rev) q
    h.size k.link m.link (h.both.trials r k p) (h'.both.trials s m q)
  exact ⟨f,⟨hf.mem,(noChord.inside _ _ _).symm.move (noChord.inside _ _ _).symm
    ha hb h.chord hf.adj⟩,ha,hb⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

/-- A nontrivial connected pattern supported at just one of the terminals. -/
private def Twig (G : SimpleGraph V) (U : Finset V) (a b : V) :=
  ∃ P ⊆ U.erase b, 1 < P.card ∧ SafePair G P a a ∧ Linked G P

private lemma Twig.carry (h : Twig G U a b) (hp : OnePoll G (U.erase b) a H (T.erase d) c) :
    Twig H T c d := by
  obtain ⟨P,hP,hn,ht,hl⟩ := h
  have hh := pass_positive (Passage.ident G a a hP)
  rw [hp _ _ _ hn (card_le_card hP) ht hl] at hh
  obtain ⟨f,hf⟩ := count_pos hh
  have he := hf.copy.image
  exact ⟨P.image f,hf.into (Finset.Subset.refl _),by rwa [card_image_of_injective _ f.injective],
    ht.across he hf.left hf.right,he.linked_part hl⟩

omit [Fintype V] in
private lemma SafePair.branch (hl : Linked G S) (ha : a ∈ S)
    (he : L ⊆ U.erase b) (hl' : Linked G L)
    (hs : S ⊆ U.erase b) (hd : Disjoint S L)
    (ht : ∀ i ∈ L, 2 ≤ (nbr G U i).card)
    (h₁ : ∀ i ∈ L, ∀ j ∈ U, G.Adj i j → j ∈ L ∨ j ∈ S)
    (h₂ : ∃ i ∈ L, ∃ j ∈ S, G.Adj i j) : Twig G U a b := by
  let keep (A : Finset V) := Linked G A ∧ a ∈ A ∧ ∀ i ∈ L, ∀ j ∈ S, G.Adj i j → j ∈ A
  let F := S.powerset.filter keep
  have hS : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),hl,ha,
    fun _ _ _ hj _ => hj⟩
  obtain ⟨A,hA,hm⟩ := exists_min_image F Finset.card ⟨_,hS⟩
  obtain ⟨hA',hlA,haA,keepA⟩ := mem_filter.mp hA
  have hA := mem_powerset.mp hA'
  obtain ⟨i,hi,j,hj,hij⟩ := h₂
  have hh : Linked G (A ∪ L) := by
    have h := hlA.join_at (hl'.insert_vertex hi hij) (keepA _ hi _ hj hij)
      (mem_insert_self j L)
    rwa [union_insert,insert_eq_of_mem (mem_union_left L (keepA _ hi _ hj hij))] at h
  have hn : 1 < (A ∪ L).card :=
    one_lt_card.mpr ⟨a,mem_union_left _ haA,i,mem_union_right _ hi,
      fun e => disjoint_left.mp hd ha (e.symm ▸ hi)⟩
  refine ⟨_,union_subset (hA.trans hs) he,hn,⟨mem_union_left _ haA,mem_union_left _ haA,?_⟩,hh⟩
  intro v hv hva _
  rcases mem_union.mp hv with hv|hv
  · by_contra h
    have hdeg : (nbr G A v).card ≤ 1 :=
      (card_le_card (nbr_le _ _ (show A ⊆ A ∪ L from subset_union_left))).trans (by omega)
    have hn' : A.erase v ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hA),
        hlA.shave hv hdeg haA hva,mem_erase.mpr ⟨hva.symm,haA⟩,?_⟩
      intro i hi j hj he'
      refine mem_erase.mpr ⟨?_,keepA _ hi _ hj he'⟩
      intro heq
      subst j
      have h₂ := hlA.add_edge_deg hv haA hva
        (show i ∉ A from fun h => disjoint_left.mp hd (hA h) hi) he'.symm
      exact h (h₂.trans (card_le_card (nbr_le _ _ (insert_subset
        (mem_union_right _ hi) subset_union_left))))
    exact (card_erase_lt_of_mem hv).not_ge (hm _ hn')
  refine (ht _ hv).trans (card_le_card ?_)
  intro k hk
  obtain ⟨hk,hvk⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨(h₁ _ hv _ hk hvk).elim (mem_union_right _)
    (fun h => mem_union_left _ (keepA _ hv _ h hvk)),hvk⟩

omit [Fintype V] in
private lemma Network.trapped (r : Network G U a b) (hl : Linked G (innerPair U a b))
    (hP : P ⊆ innerPair U a b) (h : ReachesBoth G P a b)
    (hp : Piece G L (innerPair U a b \ P)) (hc : Linked G L) (hw : L.Nonempty)
    (hb : ¬ Door G L b) : Twig G U a b := by
  obtain ⟨i,hi,he⟩ := h.2.1
  have hs := hp.1.trans sdiff_subset
  have hn (v) (hv : v ∈ L) : v ∉ P := (mem_sdiff.mp (hp.1 hv)).2
  have hd : Disjoint (insert a P) L :=
    disjoint_insert_left.mpr ⟨fun ha => r.run.left (hs ha),disjoint_right.mpr (fun _ hv => hn _ hv)⟩
  have he' : innerPair U a b ⊆ U.erase b :=
    fun _ hi => mem_erase.mpr ⟨(inner_iff.mp hi).2.2,(inner_iff.mp hi).1⟩
  refine SafePair.branch (h.1.insert_vertex hi he) (mem_insert_self a P) (hs.trans he') hc
    (insert_subset (mem_erase.mpr ⟨r.ne,r.start⟩) (hP.trans he')) hd ?_ ?_ ?_
  · intro j hj
    have hm := r.run.degree (hs hj)
    rwa [fullPair.mk r.start r.finish] at hm
  · intro j hj k hk he
    by_cases hka : k = a
    · exact .inr (mem_insert.mpr (.inl hka))
    by_cases hkp : k ∈ P
    · exact .inr (mem_insert_of_mem hkp)
    have hkb : k ≠ b := fun h => hb ⟨_,hj,h ▸ he⟩
    exact .inl (hp.2 _ hj _ (mem_sdiff.mpr ⟨inner_iff.mpr ⟨hk,hka,hkb⟩,hkp⟩) he)
  obtain ⟨v,hv⟩ := hw
  obtain ⟨j,hj,k,hk,hk',he⟩ := hl.out hs hv (hP hi) (fun hv => hn _ hv hi)
  have hkp : k ∈ P := Classical.byContradiction fun h =>
    hk' (hp.2 _ hj _ (mem_sdiff.mpr ⟨hk,h⟩) he)
  exact ⟨_,hj,_,mem_insert_of_mem hkp,he⟩

omit [Fintype V] in
private lemma Network.alternate (r : Network G U a b) (hm : ¬ HasK4Minor G)
    (hl : Linked G (innerPair U a b)) (hP : P ⊂ innerPair U a b)
    (h : ReachesBoth G P a b) : Twig G U a b ∨ Twig G U b a := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hP.2
  obtain ⟨L,hi',hc,hp⟩ := component_at G hi
  by_cases hb : Door G L b
  swap
  · exact .inl (r.trapped hl hP.1 h hp hc ⟨_,hi'⟩ hb)
  by_cases ha : Door G L a
  swap
  · refine .inr (r.rev.trapped (P := P) ?_ ?_ ⟨h.1,h.2.2,h.2.1⟩ ?_ hc ⟨_,hi'⟩ ha)
    · rwa [inner_symm]
    · rw [inner_symm]; exact hP.1
    rw [inner_symm]; exact hp
  have hw : (innerPair U a b).Nonempty := ⟨_,(mem_sdiff.mp hi).1⟩
  obtain ⟨z,_,hz⟩ := outside_barrier hm r.run.right r.ext (r.run.test hw hl).1
  exact ((mem_sdiff.mp (hp.1 (hz _ (hp.1.trans sdiff_subset) ⟨hc,ha,hb⟩))).2 (hz _ hP.1 h)).elim

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

private lemma MinimalLink.no_high (p : MinimalLink G P a b) (hs : S ⊆ P)
    (ht : ∀ i ∈ S, i ≠ a → 2 ≤ (nbr G S i).card) : ∀ i ∈ S, i = a := by
  induction P using Finset.strongInductionOn generalizing b with
  | _ P ih =>
    by_cases h : b = a
    · exact fun i hi => card_le_one_iff.mp ((p.eq_one.mp h.symm).le) (hs hi) p.2.1
    have hb : b ∉ S := fun hv => p.tip_degree.not_gt
      ((ht _ hv h).trans (card_le_card (nbr_le _ _ hs)))
    have q : MinimalLink G P b a :=
      ⟨p.1,p.2.2.1,p.2.1,fun X hX hb ha => p.2.2.2 _ hX ha hb⟩
    obtain ⟨j,hj,_⟩ := q.tail h
    have q' : MinimalLink G (P.erase b) a j :=
      ⟨hj.1,hj.2.2.1,hj.2.1,fun X hX ha hj' => hj.2.2.2 _ hX hj' ha⟩
    exact ih _ (erase_ssubset p.2.2.1) q' (fun i hi => mem_erase.mpr ⟨fun e => hb (e ▸ hi),hs hi⟩)

private lemma ReachesBoth.link (h : ReachesBoth G P a b) : Linked G (fullPair a b P) := by
  obtain ⟨hl,⟨i,hi,he⟩,j,hj,hj'⟩ := h
  exact (hl.insert_vertex hi he).insert_vertex (mem_insert_of_mem hj) hj'

private lemma TestRun.pair (h : TestRun G P a b) : SafePair G (fullPair a b P) a b :=
  ⟨fullPair.here ..,fullPair.there ..,fun _ hi ha hb =>
    h.2 _ (((fullPair.mem.mp hi).resolve_left hb).resolve_left ha)⟩

private lemma TestRun.unite (h : TestRun G P a b) (k : TestRun G Q a b) :
    Linked G (fullPair a b (P ∪ Q)) ∧ SafePair G (fullPair a b (P ∪ Q)) a b := by
  have hh : fullPair a b P ∪ fullPair a b Q = fullPair a b (P ∪ Q) := by
    ext; simp only [mem_union,fullPair.mem]; tauto
  rw [← hh]
  refine ⟨h.1.link.join_at k.1.link (fullPair.here ..) (fullPair.here ..),
    mem_union_left _ h.pair.1,mem_union_left _ h.pair.2.1,?_⟩
  intro i hi ha hb
  exact (mem_union.mp hi).elim
    (fun hi => (h.pair.2.2 _ hi ha hb).trans (card_le_card (nbr_le _ _ subset_union_left)))
    (fun hi => (k.pair.2.2 _ hi ha hb).trans (card_le_card (nbr_le _ _ subset_union_right)))

private lemma fullPair.within (hp : P ⊆ innerPair U a b) (ha : a ∈ U) (hb : b ∈ U) :
    fullPair a b P ⊆ U :=
  insert_subset hb (insert_subset ha (fun _ hi => (inner_iff.mp (hp hi)).1))

private lemma fullPair.smaller (hp : P ⊂ innerPair U a b) (ha : a ∈ U) (hb : b ∈ U) :
    fullPair a b P ⊂ U := by
  refine ⟨fullPair.within hp.1 ha hb,fun hh => hp.2 ?_⟩
  intro i hi
  obtain ⟨hi,h₁,h₂⟩ := inner_iff.mp hi
  exact ((fullPair.mem.mp (hh hi)).resolve_left h₂).resolve_left h₁

private lemma Passage.inside (h : Passage G S H T a b c d f)
    (hp : P ⊆ innerPair S a b) : P.image f ⊆ innerPair T c d := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨hk,h₁,h₂⟩ := inner_iff.mp (hp hk)
  exact inner_iff.mpr ⟨h.sub _ hk,by rw [← h.left]; exact f.injective.ne h₁,
    by rw [← h.right]; exact f.injective.ne h₂⟩

private lemma Passage.bridge (h : Passage G S H T a b c d f)
    (hp : fullPair a b P ⊆ S) (ht : ReachesBoth G P a b) :
    ReachesBoth H (P.image f) c d := by
  have hs := fullPair.sub.trans hp
  obtain ⟨hl,⟨i,hi,he⟩,j,hj,hj'⟩ := ht
  exact ⟨h.along hs hl,⟨_,mem_image_of_mem f hi,h.left ▸ (h.copy _ (hs hi) _
    (hp (fullPair.here ..))).mp he⟩,_,mem_image_of_mem f hj,h.right ▸
      (h.copy _ (hs hj) _ (hp (fullPair.there ..))).mp hj'⟩

private lemma Network.mini (r : Network G U a b) (hp : Piece G P (innerPair U a b))
    (hl : Linked G P) (hw : P.Nonempty) :
    ∃ Q ⊆ P, TestRun G Q a b ∧ MinimalLink (noChord G a b) (fullPair a b Q) a b := by
  let K := noChord G a b
  have hk := noChord.inside G a b
  have h₂ := ((r.run.step hp).test hw hl).1
  have he := fullPair.inner (a := a) (b := b) (A := P)
    (fun h => r.run.left (hp.1 h)) (fun h => r.run.right (hp.1 h))
  have h₃ : ReachesBoth K P a b := by
    have h₄ := hk.bridge (S := fullPair a b P) (by rw [he]; exact h₂)
    rwa [he] at h₄
  obtain ⟨W,p⟩ := choose_route h₃.link (fullPair.here ..) (fullPair.there ..)
  refine ⟨innerPair W a b,?_,⟨hk.symm.bridge (p.bridge (noChord.missing _ _ _) r.ne),?_⟩,?_⟩
  · intro i hi
    obtain ⟨hi,h₁,h₂⟩ := inner_iff.mp hi
    exact ((fullPair.mem.mp (p.sub hi)).resolve_left h₂).resolve_left h₁
  · rw [fullPair.mk p.safe.1 p.safe.2.1]
    intro i hi
    obtain ⟨hi,h₁,h₂⟩ := inner_iff.mp hi
    refine (p.safe.2.2 _ hi h₁ h₂).trans (card_le_card ?_)
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩
  rw [fullPair.mk p.safe.1 p.safe.2.1]
  exact p.path

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Network.wall (r : Network G U a b) (s : Network H T c d)
    (hm : ¬ HasK4Minor H) (hl : Linked H (innerPair T c d))
    (h : BothPoll G U a b H T c d)
    (h₁ : TestRun G P a b) (h₂ : TestRun G Q a b) (hd : Disjoint P Q)
    (hp : P ∪ Q ⊂ innerPair U a b) : False := by
  obtain ⟨hl',ht⟩ := h₁.unite h₂
  obtain ⟨f,hf⟩ := h.open_test r.ne (fullPair.smaller hp r.start r.finish) ht hl'
  have he := fullPair.inner (show a ∉ P ∪ Q from fun h => r.run.left (hp.1 h))
    (show b ∉ P ∪ Q from fun h => r.run.right (hp.1 h))
  have hP : P.image f ⊆ innerPair T c d := hf.inside (by rw [he]; exact subset_union_left)
  have hQ : Q.image f ⊆ innerPair T c d := hf.inside (by rw [he]; exact subset_union_right)
  have hP' := hf.bridge (insert_subset_insert _ (insert_subset_insert _ subset_union_left)) h₁.1
  have hQ' := hf.bridge (insert_subset_insert _ (insert_subset_insert _ subset_union_right)) h₂.1
  obtain ⟨i,hi,_⟩ := hP'.2.1
  obtain ⟨z,_,hz⟩ := outside_barrier hm s.run.right s.ext (s.run.test ⟨_,hP hi⟩ hl).1
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (hz _ hP hP')
  obtain ⟨k,hk,hk'⟩ := mem_image.mp (hz _ hQ hQ')
  exact disjoint_left.mp hd hj (f.injective (hk'.trans hj'.symm) ▸ hk)

omit [Fintype V] in
private lemma Network.another (_r : Network G U a b) (hn : ¬ Linked G (innerPair U a b))
    (hp : Piece G P (innerPair U a b)) (hl : Linked G P) :
    ∃ Q, Piece G Q (innerPair U a b) ∧ Linked G Q ∧ Q.Nonempty ∧ Disjoint P Q := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ innerPair U a b ⊆ P from
    fun h => hn ((Finset.Subset.antisymm hp.1 h) ▸ hl))
  obtain ⟨Q,hi',hl',hq⟩ := component_at G (mem_sdiff.mp hi).1
  have hs := hl'.within hp.inverse hq.1 hi' hi
  exact ⟨Q,hq,hl',⟨_,hi'⟩,disjoint_right.mpr fun _ hi => (mem_sdiff.mp (hs hi)).2⟩

omit [Fintype V] in
private lemma Network.no_probe (_r : Network G U a b) (hp : Piece G P (innerPair U a b))
    (h : MinimalLink (noChord G a b) (fullPair a b P) a b)
    (ht : SafePair G S a a) (hs : S ⊆ U.erase b) : Disjoint S P := by
  let X := S ∩ insert a P
  have hx : X ⊆ fullPair a b P := inter_subset_right.trans (subset_insert _ _)
  have high (i) (hi : i ∈ X) (ha : i ≠ a) : 2 ≤ (nbr (noChord G a b) X i).card := by
    obtain ⟨hi,h₁⟩ := mem_inter.mp hi
    have hv := (mem_insert.mp h₁).resolve_left ha
    have hb := (inner_iff.mp (hp.1 hv)).2.2
    refine (ht.2.2 i hi ha ha).trans (card_le_card ?_)
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨hj,?_⟩,((noChord.inside _ _ _) _ ha hb _).mp he⟩
    by_cases hja : j = a
    · exact mem_insert.mpr (.inl hja)
    have hj' := mem_erase.mp (hs hj)
    exact mem_insert_of_mem (hp.2 _ hv _ (inner_iff.mpr ⟨hj'.2,hja,hj'.1⟩) he)
  exact disjoint_left.mpr fun i hi hv => (inner_iff.mp (hp.1 hv)).2.1
    (h.no_high hx high i (mem_inter.mpr ⟨hi,mem_insert_of_mem hv⟩))

private lemma Poll.conflict (h : Poll G U a b H T c d) (r : Network G U a b) (s : Network H T c d)
    (hm : ¬ HasK4Minor H) (hn : ¬ Linked G (innerPair U a b))
    (hl : Linked H (innerPair T c d)) (ht : Twig G U a b) : False := by
  obtain ⟨S,hs,hS,ht,_⟩ := ht
  obtain ⟨i,hi,hne⟩ := exists_mem_ne hS a
  obtain ⟨hi₁,hi₂⟩ := mem_erase.mp (hs hi)
  obtain ⟨P,hi',hp',hp⟩ := component_at G (inner_iff.mpr ⟨hi₂,hne,hi₁⟩)
  obtain ⟨Q,hq,hq',hw,hd⟩ := r.another hn hp hp'
  obtain ⟨R,hR,h₁,h₂⟩ := r.mini hp hp' ⟨_,hi'⟩
  have h₃ : R ⊂ P := by
    refine ⟨hR,fun he => ?_⟩
    have hh := Finset.Subset.antisymm hR he
    subst R
    exact disjoint_left.mp (r.no_probe hp h₂ ht hs) hi hi'
  exact r.wall s hm hl h.both h₁ ((r.run.step hq).test hw hq') (hd.mono_left hR)
    ⟨union_subset (hR.trans hp.1) hq.1,fun he => h₃.2 fun _ hj =>
      (mem_union.mp (he (hp.1 hj))).resolve_right (disjoint_left.mp hd hj)⟩

omit [Fintype V] in
private lemma Network.inner_card (r : Network G U a b) : (innerPair U a b).card + 2 = U.card := by
  have h₁ := card_erase_add_one r.start
  have h₂ := card_erase_add_one (mem_erase.mpr ⟨r.ne.symm,r.finish⟩)
  unfold innerPair
  omega

omit [Fintype V] in
private lemma nonempty_unlinked (hn : ¬ Linked G A) : A.Nonempty := by
  by_contra hw
  exact hn fun _ _ hi => (hw ⟨_,hi⟩).elim

private lemma Poll.connected (h : Poll G U a b H T c d) (r : Network G U a b) (s : Network H T c d)
    (hm : ¬ HasK4Minor H) (hl : Linked H (innerPair T c d)) :
    Linked G (innerPair U a b) := by
  by_contra hn
  obtain ⟨i,hi⟩ := nonempty_unlinked hn
  obtain ⟨P,hi',hl',hp⟩ := component_at G hi
  have hP := (r.run.step hp).test ⟨_,hi'⟩ hl'
  have hp' : P ⊂ innerPair U a b := ⟨hp.1,fun he => hn ((Finset.Subset.antisymm hp.1 he) ▸ hl')⟩
  obtain ⟨f,hf⟩ := h.both.open_test r.ne (fullPair.smaller hp' r.start r.finish)
    hP.pair hP.1.link
  have he := fullPair.inner (show a ∉ P from fun h => r.run.left (hp.1 h))
    (show b ∉ P from fun h => r.run.right (hp.1 h))
  have hs : P.image f ⊂ innerPair T c d := by
    refine ⟨hf.inside (by rw [he]),fun hh => ?_⟩
    have h₁ := card_lt_card hp'
    have h₂ := card_le_card hh
    rw [card_image_of_injective _ f.injective] at h₂
    have h₃ := r.inner_card
    have h₄ := s.inner_card
    have h₅ := h.size
    omega
  have h' := h.symm r.start r.finish s.start s.finish
  rcases s.alternate hm hl hs (hf.bridge (Finset.Subset.refl _) hP.1) with ht|ht
  · exact h.conflict r s hm hn hl (ht.carry h'.left)
  exact h.rev.conflict r.rev s.rev hm (by rwa [inner_symm]) (by rwa [inner_symm])
    (ht.carry h'.right)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

/-- Counts against single connected pieces, including maximal pieces. -/
private def PanelCounts (G : SimpleGraph V) (A : Finset V) (a b : V)
    (H : SimpleGraph V) (B : Finset V) (c d : V) :=
  ∀ P ⊆ A, TestRun G P a b →
    tally (Passage G (fullPair a b P) G (fullPair a b A) a b a b) =
    tally (Passage G (fullPair a b P) H (fullPair c d B) a b c d)

private lemma BothPoll.panels (h : BothPoll G U a b H T c d) (r : Network G U a b)
    (s : Network H T c d) (hn : ¬ Linked G (innerPair U a b)) :
    PanelCounts G (innerPair U a b) a b H (innerPair T c d) c d := by
  intro P hp ht
  have hp' : P ⊂ innerPair U a b := ⟨hp,fun he => hn ((Finset.Subset.antisymm hp he) ▸ ht.1.1)⟩
  rw [fullPair.mk r.start r.finish,fullPair.mk s.start s.finish]
  exact h _ _ _ _ r.ne (card_lt_card (fullPair.smaller hp' r.start r.finish)) ht.pair ht.1.link

omit [Fintype V] in
private lemma fullPair.mono (h : P ⊆ A) (a b : V) : fullPair a b P ⊆ fullPair a b A :=
  insert_subset_insert _ (insert_subset_insert _ h)

omit [Fintype V] in
private lemma Run.subset (r : Run G A a b) (hp : P ⊆ A) :
    innerPair (fullPair a b P) a b = P :=
  fullPair.inner (fun h => r.left (hp h)) (fun h => r.right (hp h))

omit [Fintype V] in
private lemma Passage.mid (hf : Passage G (fullPair a b P) H (fullPair c d B) a b c d f)
    (r : Run G A a b) (s : Run H B c d) (hp : P ⊆ A) : P.image f ⊆ B := by
  have h := hf.inside (P := P) (by rw [r.subset hp])
  rwa [fullPair.inner s.left s.right] at h

omit [Fintype V] in
private lemma Passage.localize (hf : Passage G (fullPair a b P) H (fullPair c d B) a b c d f)
    (hs : P.image f ⊆ Q) : Passage G (fullPair a b P) H (fullPair c d Q) a b c d f := by
  refine ⟨hf.copy,?_,hf.left,hf.right⟩
  intro i hi
  rcases fullPair.mem.mp hi with h|h|h
  · rw [h,hf.right]; exact fullPair.there ..
  · rw [h,hf.left]; exact fullPair.here ..
  exact fullPair.sub (hs (mem_image_of_mem f h))

omit [Fintype V] in
private lemma Passage.enlarge (hf : Passage G S H T a b c d f) (ht : T ⊆ U) :
    Passage G S H U a b c d f :=
  ⟨hf.copy,fun _ hi => ht (hf.sub _ hi),hf.left,hf.right⟩

private lemma panel_split (r : Run G A a b) (s : Run H B c d) (hp : P ⊆ A)
    (ht : TestRun G P a b) (hq : Piece H Q B) :
    tally (Passage G (fullPair a b P) H (fullPair c d B) a b c d) =
    tally (Passage G (fullPair a b P) H (fullPair c d Q) a b c d) +
    tally (Passage G (fullPair a b P) H (fullPair c d (B \ Q)) a b c d) := by
  let M (C) := Passage G (fullPair a b P) H (fullPair c d C) a b c d
  obtain ⟨i,hi,_⟩ := ht.1.2.1
  unfold tally
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : M B f
  swap
  · have h₁ : ¬ M Q f := fun h => hf (h.enlarge (fullPair.mono hq.1 _ _))
    have h₂ : ¬ M (B \ Q) f := fun h => hf (h.enlarge (fullPair.mono sdiff_subset _ _))
    rw [if_neg hf,if_neg h₁,if_neg h₂,zero_add]
  have hl := hf.along fullPair.sub ht.1.1
  have hs := hf.mid r s hp
  have hi' := mem_image_of_mem f hi
  by_cases he : f i ∈ Q
  · have h₁ : M Q f := hf.localize (hl.within hq hs hi' he)
    have h₂ : ¬ M (B \ Q) f := fun h => (mem_sdiff.mp (h.mid r (s.step hq.inverse) hp hi')).2 he
    rw [if_pos hf,if_pos h₁,if_neg h₂,add_zero]
  have h₁ : ¬ M Q f := fun h => he (h.mid r (s.step hq) hp hi')
  have h₂ : M (B \ Q) f := hf.localize
    (hl.within hq.inverse hs hi' (mem_sdiff.mpr ⟨hs hi',he⟩))
  rw [if_pos hf,if_neg h₁,if_pos h₂,zero_add]

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

omit [Fintype V] in
private lemma Passage.after_map (h : Passage K S G P i j a b f)
    (he : Moves G P H Q e) (hl : e a = c) (hr : e b = d) :
    Passage K S H Q i j c d (f.trans e) :=
  ⟨fun _ hi _ hj => (h.copy _ hi _ hj).trans (he.adj _ (h.sub _ hi) _ (h.sub _ hj)),
    fun _ hi => (he.mem _).mp (h.sub _ hi),(congrArg e h.left).trans hl,
    (congrArg e h.right).trans hr⟩

private lemma OrderedIso.post (he : OrderedIso G P a b H Q c d) (K : SimpleGraph V)
    (S : Finset V) (i j : V) :
    tally (Passage K S G P i j a b) = tally (Passage K S H Q i j c d) := by
  obtain ⟨e,he,ha,hb⟩ := he
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun f => f.trans e,fun f => f.trans e.symm,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro f
  refine ⟨fun h => h.after_map he ha hb,fun h => ?_⟩
  have hh : Passage K S G P i j a b (E.symm (E f)) := h.after_map he.inverse
    (e.symm_apply_eq.mpr ha.symm) (e.symm_apply_eq.mpr hb.symm)
  rwa [E.symm_apply_apply] at hh

private lemma PanelCounts.cancel (h : PanelCounts G A a b H B c d)
    (r : Run G A a b) (s : Run H B c d) (hx : Piece G X A) (hy : Piece H Y B)
    (he : OrderedIso G (fullPair a b X) a b H (fullPair c d Y) c d) :
    PanelCounts G (A \ X) a b H (B \ Y) c d := by
  intro P hp ht
  have hp' := hp.trans sdiff_subset
  have hh := h _ hp' ht
  rw [panel_split r r hp' ht hx,panel_split r s hp' ht hy,he.post] at hh
  exact Nat.add_left_cancel hh

omit [Fintype V] in
private lemma Run.card_pair (r : Run G A a b) : (fullPair a b A).card = A.card + 2 := by
  simp [fullPair,card_insert_of_notMem,r.left,r.right,r.ne.symm]

private lemma PanelCounts.take (h : PanelCounts G A a b H B c d)
    (r : Run G A a b) (s : Run H B c d) (hx : Piece G X A) (hl : Linked G X)
    (hn : X.Nonempty) :
    ∃ Y, Piece H Y B ∧ Linked H Y ∧ Y.Nonempty ∧ X.card ≤ Y.card ∧
      ∃ f, Passage G (fullPair a b X) H (fullPair c d Y) a b c d f := by
  have hp := pass_positive (Passage.ident G a b (fullPair.mono hx.1 a b))
  rw [h _ hx.1 ((r.step hx).test hn hl)] at hp
  obtain ⟨f,hf⟩ := count_pos hp
  have hs := hf.mid r s hx.1
  obtain ⟨i,hi⟩ := hn
  obtain ⟨Y,hi',hl',hy⟩ := component_at H (hs (mem_image_of_mem f hi))
  have hh := (hf.along fullPair.sub hl).within hy hs (mem_image_of_mem f hi) hi'
  have he := card_le_card hh
  rw [card_image_of_injective _ f.injective] at he
  exact ⟨Y,hy,hl',⟨_,hi'⟩,he,f,hf.localize hh⟩

private lemma PanelCounts.extract (h : PanelCounts G A a b H B c d)
    (k : PanelCounts H B c d G A a b)
    (r : Run G A a b) (s : Run H B c d) (hn : A.Nonempty) :
    ∃ X Y, Piece G X A ∧ Piece H Y B ∧ X.Nonempty ∧ X.card = Y.card ∧
      OrderedIso G (fullPair a b X) a b H (fullPair c d Y) c d := by
  let S := A.powerset.filter fun P => Linked G P ∧ Piece G P A ∧ P.Nonempty
  have hS (P : Finset V) (hl : Linked G P) (hp : Piece G P A) (hne : P.Nonempty) :
      P ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hp.1,hl,hp,hne⟩
  obtain ⟨i,hi⟩ := hn
  obtain ⟨P,hi',hl,hp⟩ := component_at G hi
  obtain ⟨X,hX,hm⟩ := exists_max_image S Finset.card ⟨P,hS P hl hp ⟨_,hi'⟩⟩
  obtain ⟨_,hX,hx,hn⟩ := mem_filter.mp hX
  obtain ⟨Y,hy,hY,hw,h₁,f,hf⟩ := h.take r s hx hX hn
  obtain ⟨Z,hz,hZ,hw',h₂,_⟩ := k.take s r hy hY hw
  have he := le_antisymm h₁ (h₂.trans (hm _ (hS _ hZ hz hw')))
  exact ⟨X,Y,hx,hy,hn,he,hf.onto (by rw [(r.step hx).card_pair,(s.step hy).card_pair,he])⟩

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

private lemma OrderedIso.empty (G H : SimpleGraph V) (hn : a ≠ b) (hn' : c ≠ d)
    (he : G.Adj a b ↔ H.Adj c d) :
    OrderedIso G (fullPair a b ∅) a b H (fullPair c d ∅) c d := by
  have h : Moves G ∅ H ∅ (Equiv.refl V) :=
    ⟨fun _ => Iff.rfl,fun i hi => (notMem_empty i hi).elim⟩
  obtain ⟨f,hf,ha,_⟩ := h.grow (notMem_empty a) (notMem_empty c)
    (fun i hi => (notMem_empty i hi).elim)
  obtain ⟨g,hg,hb,hg'⟩ := hf.grow (a := b) (c := d) (by simp [hn.symm]) (by simp [hn'.symm])
    (by
      intro i hi
      have hi' : i = a := by simpa using hi
      rw [hi',ha,G.adj_comm,H.adj_comm,he])
  exact ⟨g,hg,(hg' _ (mem_insert_self _ _)).trans ha,hb⟩

private lemma OrderedIso.parallel (r : Run G A a b) (s : Run H B c d)
    (hx : Piece G X A) (hy : Piece H Y B) (he : A.card = B.card)
    (h : OrderedIso G (fullPair a b X) a b H (fullPair c d Y) c d)
    (k : OrderedIso G (fullPair a b (A \ X)) a b H (fullPair c d (B \ Y)) c d) :
    OrderedIso G (fullPair a b A) a b H (fullPair c d B) c d := by
  obtain ⟨f,hf,ha,hb⟩ := h
  obtain ⟨g,hg,hc,hd⟩ := k
  let t := fun i => if i ∈ X then f i else g i
  have va : t a = c := by simp [t,show a ∉ X from fun h => r.left (hx.1 h),hc]
  have vb : t b = d := by simp [t,show b ∉ X from fun h => r.right (hx.1 h),hd]
  have left (i) (hi : i ∈ X) : t i = f i ∧ t i ∈ Y := by
    rw [show t i = f i from if_pos hi]
    have h₁ := fullPair.mem.mp ((hf.mem _).mp (fullPair.sub hi))
    refine ⟨rfl,(h₁.resolve_left ?_).resolve_left ?_⟩
    · exact fun e => r.right (hx.1 (f.injective (e.trans hb.symm) ▸ hi))
    exact fun e => r.left (hx.1 (f.injective (e.trans ha.symm) ▸ hi))
  have right (i) (hi : i ∈ fullPair a b A) (hn : i ∉ X) :
      t i = g i ∧ i ∈ fullPair a b (A \ X) ∧ t i ∉ Y := by
    have h₁ : i ∈ fullPair a b (A \ X) := fullPair.mem.mpr
      ((fullPair.mem.mp hi).imp_right (Or.imp_right fun hh => mem_sdiff.mpr ⟨hh,hn⟩))
    refine ⟨if_neg hn,h₁,?_⟩
    rw [show t i = g i from if_neg hn]
    rcases fullPair.mem.mp ((hg.mem _).mp h₁) with h|h|h
    · rw [h]; exact (s.step hy).right
    · rw [h]; exact (s.step hy).left
    exact (mem_sdiff.mp h).2
  have cross (i) (hi : i ∈ X) (j) (hj : j ∈ fullPair a b A) (hn : j ∉ X) :
      H.Adj (t i) (t j) ↔ G.Adj i j := by
    rcases fullPair.mem.mp hj with e|e|h
    · rw [e,vb,(left _ hi).1,← hb]
      exact (hf.adj _ (fullPair.sub hi) _ (fullPair.there ..)).symm
    · rw [e,va,(left _ hi).1,← ha]
      exact (hf.adj _ (fullPair.sub hi) _ (fullPair.here ..)).symm
    have h₁ : t j ∈ B := by
      rw [(right _ hj hn).1]
      have hv := fullPair.mem.mp ((hg.mem _).mp (right _ hj hn).2.1)
      exact (mem_sdiff.mp ((hv.resolve_left (fun e =>
        r.right (g.injective (e.trans hd.symm) ▸ h))).resolve_left
          (fun e => r.left (g.injective (e.trans hc.symm) ▸ h)))).1
    exact iff_of_false (fun e => (right _ hj hn).2.2 (hy.2 _ (left _ hi).2 _ h₁ e))
      (fun e => hn (hx.2 _ hi _ h e))
  have mt : Maps G (fullPair a b A) H (fullPair c d B) t := by
    constructor
    · intro i hi
      by_cases h : i ∈ X
      · exact fullPair.sub (hy.1 (left _ h).2)
      rw [(right _ hi h).1]
      exact fullPair.mono sdiff_subset c d ((hg.mem _).mp (right _ hi h).2.1)
    · intro i hi j hj he
      by_cases hv : i ∈ X
      · by_cases hw : j ∈ X
        · rw [(left _ hv).1,(left _ hw).1] at he
          exact f.injective he
        exact ((right _ hj hw).2.2 (he ▸ (left _ hv).2)).elim
      by_cases hw : j ∈ X
      · exact ((right _ hi hv).2.2 (he.symm ▸ (left _ hw).2)).elim
      rw [(right _ hi hv).1,(right _ hj hw).1] at he
      exact g.injective he
    intro i hi j hj
    by_cases hv : i ∈ X
    · by_cases hw : j ∈ X
      · rw [(left _ hv).1,(left _ hw).1]
        exact (hf.adj _ (fullPair.sub hv) _ (fullPair.sub hw)).symm
      exact cross _ hv _ hj hw
    by_cases hw : j ∈ X
    · rw [H.adj_comm,G.adj_comm]; exact cross _ hw _ hi hv
    rw [(right _ hi hv).1,(right _ hj hw).1]
    exact (hg.adj _ (right _ hi hv).2.1 _ (right _ hj hw).2.1).symm
  obtain ⟨e,he,he'⟩ := mt.complete (by rw [r.card_pair,s.card_pair,he])
  exact ⟨e,he,(he' _ (fullPair.here ..)).trans va,(he' _ (fullPair.there ..)).trans vb⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma PanelCounts.resolve (h : PanelCounts G A a b H B c d)
    (k : PanelCounts H B c d G A a b)
    (r : Run G A a b) (s : Run H B c d) (he : A.card = B.card)
    (hc : G.Adj a b ↔ H.Adj c d) :
    OrderedIso G (fullPair a b A) a b H (fullPair c d B) c d := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases hn : A.Nonempty
    swap
    · have hA := Finset.not_nonempty_iff_eq_empty.mp hn
      have hB : B = ∅ := card_eq_zero.mp (by rw [← he,hA,card_empty])
      rw [hA,hB]
      exact OrderedIso.empty G H r.ne s.ne hc
    obtain ⟨X,Y,hx,hy,hw,hh,ho⟩ := h.extract k r s hn
    have hsub : A \ X ⊂ A := by
      obtain ⟨i,hi⟩ := hw
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hx.1 hi))).2 hi⟩
    have hsize : (A \ X).card = (B \ Y).card := by
      rw [card_sdiff_of_subset hx.1,card_sdiff_of_subset hy.1,he,hh]
    exact OrderedIso.parallel r s hx hy he ho (ih _ hsub (h.cancel r s hx hy ho)
      (k.cancel s r hy hx ho.symm) (r.step hx.inverse) (s.step hy.inverse) hsize)

private lemma Poll.parallel (h : Poll G U a b H T c d) (r : Network G U a b) (s : Network H T c d)
    (hn : ¬ Linked G (innerPair U a b)) (hm : ¬ Linked H (innerPair T c d)) :
    OrderedIso G U a b H T c d := by
  have h' := h.symm r.start r.finish s.start s.finish
  have hsize := Nat.add_right_cancel (r.inner_card.trans (h.size.trans s.inner_card.symm))
  have ho := (h.both.panels r s hn).resolve (h'.both.panels s r hm) r.run s.run hsize h.chord
  rwa [fullPair.mk r.start r.finish,fullPair.mk s.start s.finish] at ho

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Poll.high (h : Poll G U a b H T c d) (r : Network G U a b)
    (hl : Linked G (innerPair U a b)) (ha : 2 ≤ (nbr G (innerPair U a b) a).card) :
    2 ≤ (nbr H (innerPair T c d) c).card := by
  obtain ⟨P,hp,k,hk⟩ := two_paths hl r.run.left ha
  have hs : insert a P ⊆ U.erase b := by
    refine insert_subset (mem_erase.mpr ⟨r.ne,r.start⟩) (fun i hi => ?_)
    exact mem_erase.mpr ⟨(inner_iff.mp (hp hi)).2.2,(inner_iff.mp (hp hi)).1⟩
  obtain ⟨i,hi,he⟩ := k.hits
  have hn : 1 < (insert a P).card :=
    one_lt_card.mpr ⟨_,mem_insert_self _ _,_,mem_insert_of_mem hi,he.ne'⟩
  have ht : SafePair G (insert a P) a a :=
    ⟨mem_insert_self _ _,mem_insert_self _ _,fun _ hi h _ =>
      k.high _ ((mem_insert.mp hi).resolve_left h)⟩
  have hh := pass_positive (Passage.ident G a a hs)
  rw [h.left _ _ _ hn (card_le_card hs) ht (k.conn.insert_vertex hi he)] at hh
  obtain ⟨f,hf⟩ := count_pos hh
  have hm : (nbr G P a).image f ⊆ nbr H (innerPair T c d) c := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    obtain ⟨hl,hj⟩ := mem_filter.mp hl
    have h₁ := mem_erase.mp (hf.sub _ (mem_insert_of_mem hl))
    have h₂ := (hf.copy _ (mem_insert_self _ _) _ (mem_insert_of_mem hl)).mp hj
    rw [hf.left] at h₂
    exact mem_filter.mpr ⟨inner_iff.mpr ⟨h₁.2,h₂.ne',h₁.1⟩,h₂⟩
  have h₁ := card_le_card hm
  rw [card_image_of_injective _ f.injective] at h₁
  exact hk.trans h₁

private lemma Poll.thin (h : Poll G U a b H T c d) (r : Network G U a b) (s : Network H T c d)
    (hn : (innerPair U a b).Nonempty) (hl : Linked H (innerPair T c d))
    (ha : ¬ 2 ≤ (nbr G (innerPair U a b) a).card) :
    ∃ v w, Exit G U a b v ∧ Exit H T c d w := by
  have h' := h.symm r.start r.finish s.start s.finish
  have hs := Nat.add_right_cancel (r.inner_card.trans (h.size.trans s.inner_card.symm))
  have hn' : (innerPair T c d).Nonempty := card_pos.mp (hs ▸ card_pos.mpr hn)
  have hc : ¬ 2 ≤ (nbr H (innerPair T c d) c).card :=
    fun hh => ha (h'.high s hl hh)
  obtain ⟨v,hv⟩ := sole_of_one (r.run.left_door hn) (by omega)
  obtain ⟨w,hw⟩ := sole_of_one (s.run.left_door hn') (by omega)
  exact ⟨v,w,⟨r,hv⟩,s,hw⟩

/-- A pair of ordered terminals on a network with an external
connection can be reconstructed from proper connected two-ended tests
and one-ended tests that avoid the opposite terminal. -/
private lemma Poll.recover (h : Poll G U a b H T c d) (r : Network G U a b) (s : Network H T c d)
    (hg : ¬ HasK4Minor G) (hh : ¬ HasK4Minor H) : OrderedIso G U a b H T c d := by
  induction U using Finset.strongInductionOn generalizing T a b c d with
  | _ U ih =>
    have h' := h.symm r.start r.finish s.start s.finish
    by_cases hn : (innerPair U a b).Nonempty
    swap
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      have hs := Nat.add_right_cancel (r.inner_card.trans (h.size.trans s.inner_card.symm))
      have he' := card_eq_zero.mp (hs.symm.trans (card_eq_zero.mpr he))
      have hm := OrderedIso.empty G H r.ne s.ne h.chord
      rw [← he,fullPair.mk r.start r.finish,he,← he',fullPair.mk s.start s.finish] at hm
      exact hm
    by_cases hl : Linked G (innerPair U a b)
    swap
    · exact h.parallel r s hl (fun hk => hl (h.connected r s hh hk))
    have hl' := h'.connected s r hg hl
    by_cases ha : 2 ≤ (nbr G (innerPair U a b) a).card
    swap
    · obtain ⟨v,w,hv,hw⟩ := h.thin r s hn hl' ha
      exact hv.restore hw h.chord h.size (ih _ (erase_ssubset r.start)
        (h.peel hv hw) hv.drop hw.drop)
    by_cases hb : 2 ≤ (nbr G (innerPair U a b) b).card
    swap
    · obtain ⟨v,w,hv,hw⟩ := h.rev.thin r.rev s.rev (by rwa [inner_symm])
        (by rwa [inner_symm]) (by rwa [inner_symm])
      exact (hv.restore hw h.rev.chord h.size (ih _ (erase_ssubset r.finish)
        (h.rev.peel hv hw) hv.drop hw.drop)).rev
    have hd := h.rev.high r.rev (by rwa [inner_symm]) (by rwa [inner_symm])
    rw [inner_symm] at hd
    exact h.rails r s (r.series hg hl ha hb) (s.series hh hl' (h.high r hl ha) hd)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private structure Arm (G : SimpleGraph V) (U : Finset V) (u x i j : V) (P : Finset V) : Prop where
  stand : Stand G U u x i j
  sub : P ⊆ U.erase j
  safe : SafePair G P i i
  link : Linked G P
  many : 1 < P.card

private def Look (G : SimpleGraph V) (P : Finset V) (H : SimpleGraph V) (u x : V) :=
  pointed (CopyPart G (insert u (insert x P)) H) u u

private def Find (G : SimpleGraph V) (P : Finset V) (H : SimpleGraph V) (u x i c : V) :=
  fun f : V ≃ V => Look G P H u x f ∧ f i = c

private lemma Arm.nox (p : Arm G U u x i j P) : x ∉ P :=
  fun h => p.stand.nox (mem_erase.mp (p.sub h)).2

private lemma Arm.nou (p : Arm G U u x i j P) : u ∉ P :=
  fun h => p.stand.nou (mem_erase.mp (p.sub h)).2

private lemma Arm.fits (p : Arm G U u x i j P) : insert u (insert x P) ≠ univ := by
  have h : j ∈ U := p.stand.rev.pin
  have hh := (p.stand.off _).mp h
  intro he
  have hj : j ∈ insert u (insert x P) := by rw [he]; exact mem_univ _
  exact (mem_erase.mp (p.sub ((mem_insert.mp
    ((mem_insert.mp hj).resolve_left hh.1)).resolve_left hh.2))).1 rfl

private lemma Arm.sound (p : Arm G U u x i j P) : Sound G (insert u (insert x P)) u := by
  have h := p.safe.more p.many p.link p.nox p.stand.toPairRoot.edge.symm
  refine ⟨mem_insert_self _ _,?_⟩
  intro v hv hu
  have hv' := (mem_insert.mp hv).resolve_left hu
  by_cases he : v = x
  · rw [he]
    exact at_least_two (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem p.safe.1))
      ((p.stand.off _).mp p.stand.pin).1.symm p.stand.leaf.edge.symm p.stand.toPairRoot.edge
  exact (h.2.2 _ hv' he he).trans (card_le_card (nbr_le _ _ (subset_insert _ _)))

private lemma Arm.guide (p : Arm G U u x i j P) (s : Stand H U u x c d)
    (h : Look G P H u x f) :
    f x = x ∧ (∀ k ∈ P, f k ∈ U) ∧ ∀ k ∈ P, (k = i ↔ f k = c ∨ f k = d) := by
  have hx : x ∈ insert u (insert x P) := mem_insert_of_mem (mem_insert_self _ _)
  have h₁ := (h.1 _ (mem_insert_self _ _) _ hx).mp p.stand.leaf.edge
  rw [h.2,s.leaf] at h₁
  have hs (k) (hk : k ∈ P) : f k ∈ U := (s.off _).mpr
    ⟨fun e => p.nou (f.injective (e.trans h.2.symm) ▸ hk),
      fun e => p.nox (f.injective (e.trans h₁.symm) ▸ hk)⟩
  refine ⟨h₁,hs,?_⟩
  intro k hk
  have ha := h.1 _ hx _ (mem_insert_of_mem (mem_insert_of_mem hk))
  obtain ⟨hne,hu⟩ := mem_erase.mp (p.sub hk)
  rwa [h₁,s.contact (hs _ hk),p.stand.contact hu,or_iff_left hne] at ha

private lemma Arm.choose (p : Arm G U u x i j P) (s : Stand H U u x c d)
    (h : Look G P H u x f) : f i = c ∨ f i = d :=
  ((p.guide s h).2.2 i p.safe.1).mp rfl

private lemma Arm.reduce (p : Arm G U u x i j P) (s : Stand H U u x c d)
    (h : Find G P H u x i c f) : nail (Passage G P H (U.erase d) i i c c) u x u x f := by
  obtain ⟨hx,hs,he⟩ := p.guide s h.1
  refine ⟨⟨⟨fun _ hi _ hj => h.1.1 _ (mem_insert_of_mem (mem_insert_of_mem hi)) _
    (mem_insert_of_mem (mem_insert_of_mem hj)),?_,h.2,h.2⟩,h.1.2⟩,hx⟩
  intro k hk
  exact mem_erase.mpr ⟨fun hh => s.ne (h.2.symm.trans
    ((congrArg f ((he _ hk).mpr (.inr hh))).symm.trans hh)),hs _ hk⟩

private lemma Arm.count (p : Arm G U u x i j P) (s : Stand H U u x c d) :
    Find G P H u x i c = nail (Passage G P H (U.erase d) i i c c) u x u x := by
  funext f
  apply propext
  refine ⟨p.reduce s,?_⟩
  rintro ⟨⟨h,hu⟩,hx⟩
  refine ⟨⟨?_,hu⟩,h.left⟩
  have hh : CopyPart G (insert x P) H f := by
    apply h.copy.add_tip
    intro k hk
    obtain ⟨hne,hk'⟩ := mem_erase.mp (p.sub hk)
    obtain ⟨hne',hf⟩ := mem_erase.mp (h.sub _ hk)
    rw [hx,p.stand.contact hk',s.contact hf,or_iff_left hne,or_iff_left hne',← h.left,
      f.injective.eq_iff]
  apply hh.add_tip
  intro k _
  rw [hu,p.stand.leaf,s.leaf,← hx,f.injective.eq_iff,hx]

private lemma Arm.exclude (p : Arm G U u x i j P) (s : Stand H U u x c d)
    (h : Find G P H u x i c f) : ∀ v ∈ insert u (insert x P), f v ≠ d := by
  obtain ⟨⟨hf,hu⟩,hx⟩ := p.reduce s h
  have ht := (s.off _).mp s.rev.pin
  intro v hv
  rcases mem_insert.mp hv with h|hv
  · rw [h,hu]; exact ht.1.symm
  rcases mem_insert.mp hv with h|hv
  · rw [h,hx]; exact ht.2.symm
  exact (mem_erase.mp (hf.sub _ hv)).1

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Arm.invariant (p : Arm G U u x i j P) (h : Aligned G H σ U u x) :
    tally (Look G P G u x) = tally (Look G P H u x) := by
  have hh := h.deck.marked p.fits p.sound h.leaf.deg
  rwa [h.at_u] at hh

private lemma Arm.split (p : Arm G U u x i j P) (s : Stand H U u x c d) :
    tally (Look G P H u x) = tally (Find G P H u x i c) + tally (Find G P H u x i d) := by
  unfold tally Find
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : Look G P H u x f
  · rcases p.choose s hf with h|h
    · simp [hf,h,s.ne]
    simp [hf,h,s.ne.symm]
  simp [hf]

private lemma Arm.untie (p : Arm G U u x i j P) (r : Stand G U u x a b)
    (s : Stand H U u x c d)
    (h : tally (Find G P G u x i a) = tally (Find G P H u x i c)) :
    tally (Passage G P G (U.erase b) i i a a) = tally (Passage G P H (U.erase d) i i c c) := by
  rw [p.count r,p.count s] at h
  exact (pass_uses G G _ p.safe.1 p.safe.1 a a).unpin
    (pass_uses G H _ p.safe.1 p.safe.1 c c) p.nou p.nox r.leaf.ne
    (fun hh => r.nou (mem_erase.mp hh).2) (fun hh => r.nox (mem_erase.mp hh).2) r.leaf.ne
    (fun hh => s.nou (mem_erase.mp hh).2) (fun hh => s.nox (mem_erase.mp hh).2) r.leaf.ne h

private structure FlagArm (G : SimpleGraph V) (U : Finset V) (u x a b : V) (Q : Finset V) : Prop
    extends Arm G U u x a b Q where
  high : 2 ≤ (nbr G Q a).card

private lemma Stand.network (s : Stand H U u x c d) (hr : Robust H u) : Network H U c d := by
  refine ⟨s.pin,s.rev.pin,?_,?_⟩
  · rw [s.inner]
    exact s.toPairRoot.run ⟨Finset.Subset.refl _,fun _ _ _ h _ => h⟩ hr
  rw [s.inner]
  exact s.toPairRoot.outside (Finset.Subset.refl _)

private lemma Stand.flag (r : Stand G U u x a b) (hl : Linked G (shell G x)ᶜ)
    (ha : 2 ≤ (nbr G (shell G x)ᶜ a).card) : ∃ Q, FlagArm G U u x a b Q := by
  rw [← r.inner] at hl ha
  have hn : a ∉ innerPair U a b := fun h => (inner_iff.mp h).2.1 rfl
  obtain ⟨P,hp,k,hk⟩ := two_paths hl hn ha
  obtain ⟨i,hi,he⟩ := k.hits
  have h₁ : insert a P ⊆ U.erase b := insert_subset (mem_erase.mpr ⟨r.ne,r.pin⟩)
    (fun _ hi => mem_erase.mpr ⟨(inner_iff.mp (hp hi)).2.2,(inner_iff.mp (hp hi)).1⟩)
  exact ⟨insert a P,⟨r,h₁,⟨mem_insert_self _ _,mem_insert_self _ _,
    fun _ hi h _ => k.high _ ((mem_insert.mp hi).resolve_left h)⟩,
    k.conn.insert_vertex hi he,
    one_lt_card.mpr ⟨_,mem_insert_self _ _,_,mem_insert_of_mem hi,he.ne'⟩⟩,
    hk.trans (card_le_card (nbr_le _ _ (subset_insert _ _)))⟩

private lemma FlagArm.force (q : FlagArm G U u x a b Q) (s : Stand H U u x c d)
    (hd : (nbr H (shell H x)ᶜ d).card ≤ 1) (hf : Look G Q H u x f) : f a = c := by
  refine (q.toArm.choose s hf).resolve_right fun h => ?_
  have hv := (q.toArm.reduce s.rev ⟨hf,h⟩).1.1
  have hm : (nbr G Q a).image f ⊆ nbr H (shell H x)ᶜ d := by
    rw [← s.inner]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have h₁ := mem_erase.mp (hv.sub _ hj)
    have h₂ := (hv.copy _ q.safe.1 _ hj).mp he
    rw [h] at h₂
    exact mem_filter.mpr ⟨inner_iff.mpr ⟨h₁.2,h₁.1,h₂.ne'⟩,h₂⟩
  have h₁ := card_le_card hm
  rw [card_image_of_injective _ f.injective] at h₁
  have hh := q.high
  omega

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma FlagArm.bind (q : FlagArm G U u x a b Q) (s : Stand H U u x c d)
    (hd : (nbr H (shell H x)ᶜ d).card ≤ 1) (i : V) (P : Finset V) (e : V ≃ V) :
    tally (fun f => Find G P H u x i c f ∧ Look G Q H u x (e.trans f)) =
    if e a = i then tally (Duo G (insert u (insert x P)) (insert u (insert x Q)) u H u e)
      else 0 := by
  split
  · rename_i he
    apply congrArg tally
    funext f
    apply propext
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,(congrArg f he).symm.trans (q.force s hd h.2)⟩,h.2⟩⟩
  rename_i he
  exact sum_eq_zero fun f _ => if_neg fun h =>
    he (f.injective ((q.force s hd h.2).trans h.1.2.symm))

private lemma FlagArm.gap (q : FlagArm G U u x a b Q) (s : Stand H U u x c d)
    (hd : (nbr H (shell H x)ᶜ d).card ≤ 1)
    (p : Arm G U u x i j P) (he : e a = i)
    (hU : insert u (insert x P) ∪ (insert u (insert x Q)).image e = univ) :
    tally (Duo G (insert u (insert x P)) (insert u (insert x Q)) u H u e) = 0 := by
  refine sum_eq_zero fun f _ => if_neg fun h => ?_
  have hc := q.force s hd h.2
  have hi : f i = c := (congrArg f he).symm.trans hc
  have h₁ : f.symm d ∈ insert u (insert x P) ∪ (insert u (insert x Q)).image e := by
    rw [hU]; exact mem_univ _
  rcases mem_union.mp h₁ with hh|hh
  · exact p.exclude s ⟨h.1,hi⟩ _ hh (f.apply_symm_apply d)
  obtain ⟨v,hv,he⟩ := mem_image.mp hh
  exact q.toArm.exclude s ⟨h.2,hc⟩ _ hv ((congrArg f he).trans (f.apply_symm_apply _))

private lemma Aligned.tagged (h : Aligned G H σ U u x) (q : FlagArm G U u x a b Q)
    (s : Stand H U u x c d) (hb : (nbr G (shell G x)ᶜ b).card ≤ 1)
    (hd : (nbr H (shell H x)ᶜ d).card ≤ 1) (p : Arm G U u x i j P) :
    tally (Find G P G u x i a) = tally (Find G P H u x i c) := by
  have hh : 0 < tally (Look G Q G u x) :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨Equiv.refl _,mem_univ _,by
      rw [if_pos (show Look G Q G u x (Equiv.refl _) from ⟨fun _ _ _ _ => Iff.rfl,rfl⟩)]
      decide⟩
  apply Nat.eq_of_mul_eq_mul_right hh
  calc
    _ = tally (Find G P H u x i c) * tally (Look G Q H u x) := by
      rw [← convolution,← convolution]
      refine sum_congr rfl fun e _ => ?_
      rw [q.bind q.stand hb,q.bind s hd]
      split
      swap
      · rfl
      rename_i he
      by_cases hu : insert u (insert x P) ∪ (insert u (insert x Q)).image e = univ
      · rw [q.gap q.stand hb p he hu,q.gap s hd p he hu]
      have he' := h.deck.duo h.leaf.deg p.sound q.toArm.sound hu
      rwa [h.at_u] at he'
    _ = _ := by rw [q.toArm.invariant h]

private lemma Aligned.sorted_arms (h : Aligned G H σ U u x) (q : FlagArm G U u x a b Q)
    (s : Stand H U u x c d) (hb : (nbr G (shell G x)ᶜ b).card ≤ 1)
    (hd : (nbr H (shell H x)ᶜ d).card ≤ 1) (p : Arm G U u x i j P) :
    tally (Passage G P G (U.erase b) i i a a) =
        tally (Passage G P H (U.erase d) i i c c) ∧
    tally (Passage G P G (U.erase a) i i b b) =
        tally (Passage G P H (U.erase c) i i d d) := by
  have he := h.tagged q s hb hd p
  have he' := p.invariant h
  rw [p.split q.stand,p.split s,he] at he'
  exact ⟨p.untie q.stand s he,p.untie q.stand.rev s.rev (Nat.add_left_cancel he')⟩

private lemma Aligned.one_set (h : Aligned G H σ U u x) (r : Stand G U u x a b)
    (s : Stand H U u x c d) (hl : Linked G (shell G x)ᶜ) (hl' : Linked H (shell H x)ᶜ)
    (ha : 2 ≤ (nbr G (shell G x)ᶜ a).card) (hb : (nbr G (shell G x)ᶜ b).card ≤ 1)
    (hc : 2 ≤ (nbr H (shell H x)ᶜ c).card) (hd : (nbr H (shell H x)ᶜ d).card ≤ 1) :
    OnePoll G (U.erase b) a H (U.erase d) c ∧ OnePoll G (U.erase a) b H (U.erase c) d := by
  obtain ⟨P,p⟩ := r.flag hl ha
  obtain ⟨Q,q⟩ := s.flag hl' hc
  constructor
  · intro K S i hn _ ht hS
    exact count_both ht hS
      (fun _ hp he h₁ h₂ => (h.sorted_arms p s hb hd
        ⟨r,hp,h₁,h₂,he.symm ▸ hn⟩).1)
      (fun _ hp he h₁ h₂ => (h.flip.sorted_arms q r hd hb
        ⟨s,hp,h₁,h₂,he.symm ▸ hn⟩).1)
  intro K S i hn _ ht hS
  exact count_both ht hS
    (fun _ hp he h₁ h₂ => (h.sorted_arms p s hb hd
      ⟨r.rev,hp,h₁,h₂,he.symm ▸ hn⟩).2)
    (fun _ hp he h₁ h₂ => (h.flip.sorted_arms q r hd hb
      ⟨s.rev,hp,h₁,h₂,he.symm ▸ hn⟩).2)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma PairRoot.mean (r : PairRoot G u x a b) (hdeg : (G.neighborSet b).ncard < (G.neighborSet a).ncard)
    (ht : Thick K S) (hi : i ∈ S) (hj : j ∈ S) (he : K.Adj i j) :
    ∑ v ∈ (insert u S)ᶜ, tally (Extra K S G u x i j v) +
      tally (Mark K S G u x i) * (nbr K S j).card =
    tally (Mark K S G u x i) * (G.neighborSet b).ncard +
      tally (NextMark K S G u x i a j) * ((G.neighborSet a).ncard - (G.neighborSet b).ncard) := by
  unfold tally
  rw [sum_comm,sum_mul,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hm : Mark K S G u x i f
  swap
  · simp [Extra,NextMark,hm]
  have hs := hm.supply r.leaf hi hj he
  simp only [Extra,NextMark,hm,true_and,if_true,one_mul]
  rw [hs]
  rcases hm.options r ht hi hj he with ha|hb
  · rw [if_pos ha,one_mul,ha]
    omega
  have hn : f j ≠ a := fun h => r.ne (h.symm.trans hb)
  rw [if_neg hn,zero_mul,hb,add_zero]

private structure Contrast (G H : SimpleGraph V) (u x a b c d : V) : Prop where
  left : PairRoot G u x a b
  right : PairRoot H u x c d
  high : (G.neighborSet a).ncard = (H.neighborSet c).ncard
  low : (G.neighborSet b).ncard = (H.neighborSet d).ncard
  gap : (G.neighborSet b).ncard < (G.neighborSet a).ncard
  edge : G.Adj a b ↔ H.Adj c d

private lemma Contrast.rev (r : Contrast G H u x a b c d) : Contrast H G u x c d a b :=
  ⟨r.right,r.left,r.high.symm,r.low.symm,by rw [← r.high,← r.low];exact r.gap,r.edge.symm⟩

private lemma Aligned.sideways (h : Aligned G H σ U u x) (r : Contrast G H u x a b c d)
    (ht : Thick K S) (hu : u ∉ S) (hn : insert u S ≠ univ) (hs : S.card + 2 < Fintype.card V)
    (hi : i ∈ S) (hj : j ∈ S) (he : K.Adj i j) (ho : Oriented K S G H u x a c j i) :
    Oriented K S G H u x a c i j := by
  let E := (insert u S)ᶜ
  have hh : ∑ v ∈ E, (tally (Extra K S G u x i j v) + tally (Extra K S G u x j i v)) =
      ∑ v ∈ E, (tally (Extra K S H u x i j v) + tally (Extra K S H u x j i v)) := by
    refine sum_congr rfl fun v hv => h.extra_sum ht hi hj hu (mem_compl.mp hv) ?_
    intro h'
    have hcard := congrArg Finset.card h'
    rw [card_univ,card_insert_of_notMem (mem_compl.mp hv),card_insert_of_notMem hu] at hcard
    omega
  unfold E at hh
  rw [sum_add_distrib,sum_add_distrib] at hh
  unfold Oriented at ho ⊢
  have h₁ := r.left.mean r.gap ht hi hj he
  have h₂ := r.left.mean r.gap ht hj hi he.symm
  have h₃ := r.right.mean r.rev.gap ht hi hj he
  have h₄ := r.right.mean r.rev.gap ht hj hi he.symm
  rw [r.high,r.low,h.at_mark ht hi hn] at h₁
  rw [r.high,r.low,h.at_mark ht hj hn,ho] at h₂
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt r.rev.gap)
  omega

private lemma PairRoot.read_degree (r : PairRoot G u x a b) (ht : Thick K S)
    (hu : u ∉ S) (hs : Fintype.card V ≤ S.card + 2)
    (hd : (G.neighborSet b).ncard + 2 ≤ (G.neighborSet a).ncard)
    (hi : i ∈ S) (hj : j ∈ S) (he : K.Adj i j) :
    tally (NextMark K S G u x i a j) =
    if (G.neighborSet b).ncard < (nbr K S j).card then tally (Mark K S G u x i) else 0 := by
  unfold tally
  rw [ite_sum_zero]
  refine sum_congr rfl fun f _ => ?_
  by_cases hm : Mark K S G u x i f
  swap
  · simp [NextMark,hm]
  have h₁ := hm.supply r.leaf hi hj he
  have h₂ := card_le_card (filter_subset (fun v => G.Adj (f j) (f v)) (insert u S)ᶜ)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at h₁
  rw [card_compl,card_insert_of_notMem hu] at h₂
  rcases hm.options r ht hi hj he with ha|hb
  · rw [ha] at h₁ h₂
    have hv : (G.neighborSet b).ncard < (nbr K S j).card := by omega
    simp [NextMark,hm,ha,hv]
  rw [hb] at h₁ h₂
  have hv : ¬ (G.neighborSet b).ncard < (nbr K S j).card := by omega
  simp [NextMark,hm,hb,hv,r.ne.symm]

private lemma Aligned.direct (h : Aligned G H σ U u x) (r : Contrast G H u x a b c d)
    (ht : Thick K S) (hu : u ∉ S) (hn : insert u S ≠ univ)
    (hs : S.card + 2 < Fintype.card V ∨ (G.neighborSet b).ncard + 2 ≤ (G.neighborSet a).ncard)
    (hl : Linked K S) (hh : ∃ w ∈ S, 2 < (nbr K S w).card) :
    ∀ i ∈ S, ∀ j ∈ S, K.Adj i j → Oriented K S G H u x a c i j := by
  by_cases hv : S.card + 2 < Fintype.card V
  swap
  · have ha := hs.resolve_left hv
    have hb : (H.neighborSet d).ncard + 2 ≤ (H.neighborSet c).ncard := by
      rwa [← r.low,← r.high]
    intro i hi j hj he
    unfold Oriented
    rw [r.left.read_degree ht hu (le_of_not_gt hv) ha hi hj he,
      r.right.read_degree ht hu (le_of_not_gt hv) hb hi hj he,r.low,h.at_mark ht hi hn]
  obtain ⟨w,hw,hw'⟩ := hh
  apply hl (fun i => ∀ j ∈ S, K.Adj i j → Oriented K S G H u x a c i j) w hw
  · intro j _ _
    unfold Oriented
    rw [r.left.empty_mark ht hw hw',r.right.empty_mark ht hw hw']
  intro i hi j hj he hp v hv' he'
  have h₁ := h.sideways r ht hu hn hv hj hi he.symm (hp j hj he)
  by_cases hvi : i = v
  · exact hvi ▸ h₁
  have h₂ := h.at_mark ht hj hn
  rw [r.left.two_marks ht hj hi hv' he.symm he' hvi,
    r.right.two_marks ht hj hi hv' he.symm he' hvi] at h₂
  unfold Oriented at h₁
  rw [h₁] at h₂
  exact Nat.add_left_cancel h₂

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

private lemma Aligned.sort (h : Aligned G H σ U u x) (r₀ : Contrast G H u x a b c d)
    (hp : P ⊂ U) (ht : SafePair G P a b)
    (hl : Linked G P) (hs : P.card + 3 < Fintype.card V ∨ (G.neighborSet b).ncard + 2 ≤ (G.neighborSet a).ncard) :
    tally (Passage G P G U a b a b) = tally (Passage G P H U a b c d) := by
  have r := r₀.left
  have s := r₀.right
  have he := r₀.edge
  have r' : Stand G U u x a b := ⟨r,h.part⟩
  have s' : Stand H U u x c d := ⟨s,h.part⟩
  rcases r'.high_or_path hp.1 ht hl with q|hq
  · have hm := h.survey r s (K := G) (J := H)
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ h => h) he he _ hp ht hl
    unfold pairSum at hm
    rw [← q.turn_count G U a b,← q.turn_count H U c d] at hm
    omega
  have hx : x ∉ P := fun h => r'.nox (hp.1 h)
  have hu : u ∉ insert x P := by
    simp only [mem_insert,not_or]
    exact ⟨r.leaf.ne,fun h => r'.nou (hp.1 h)⟩
  have hn : insert u (insert x P) ≠ univ := by
    intro hh
    apply hp.2
    intro i hi
    have h' : i ∈ insert u (insert x P) := by rw [hh]; exact mem_univ _
    exact (mem_insert.mp ((mem_insert.mp h').resolve_left ((h.part _).mp hi).1)).resolve_left
      ((h.part _).mp hi).2
  have h₁ := h.direct r₀ (r'.thick_mark hp.1 ht hl) hu hn
    (by rw [card_insert_of_notMem hx]; exact hs)
    (hl.insert_vertex ht.1 r.edge.symm) hq x (mem_insert_self _ _) a
    (mem_insert_of_mem ht.1) r.edge
  unfold Oriented at h₁
  rw [r'.seen r' hp.1 ht.1 ht.2.1,r'.seen s' hp.1 ht.1 ht.2.1] at h₁
  exact (pass_uses G G U ht.1 ht.2.1 a b).unpin (pass_uses G H U ht.1 ht.2.1 c d)
    (fun h => r'.nou (hp.1 h)) hx r.leaf.ne r'.nou r'.nox r.leaf.ne
    r'.nou r'.nox r.leaf.ne h₁

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma PairRoot.shell_degree (r : PairRoot G u x a b) :
    (nbr G (shell G x) a).card = if G.Adj a b then 2 else 1 := by
  have he (i) : i ∈ nbr G (shell G x) a ↔ i = x ∨ i = b ∧ G.Adj a b := by
    rw [nbr,mem_filter]
    constructor
    · rintro ⟨hi,ha⟩
      rcases r.shell_cases hi with h|h|h|h
      · exact .inl h
      · rw [h] at ha
        exact (r.edge.ne' ((r.leaf _).mp ha.symm)).elim
      · exact (ha.ne' h).elim
      exact .inr ⟨h,h ▸ ha⟩
    rintro (h|⟨h,hh⟩)
    · rw [h]; exact ⟨shell_center ..,r.edge.symm⟩
    rw [h]; exact ⟨r.rev.in_shell,hh⟩
  split
  · rename_i hh
    rw [show nbr G (shell G x) a = {x,b} from by ext; simp [he,hh],card_pair r.rev.edge.ne]
  rename_i hh
  rw [show nbr G (shell G x) a = {x} from by ext; simp [he,hh],card_singleton]

private lemma Contrast.left_card (r : Contrast G H u x a b c d) :
    (nbr G (shell G x)ᶜ a).card = (nbr H (shell H x)ᶜ c).card := by
  have h₁ := total_neighbors G (shell G x) a
  have h₂ := total_neighbors H (shell H x) c
  rw [r.high,r.left.shell_degree,r.edge,← r.right.shell_degree] at h₁
  exact Nat.add_left_cancel (h₁.trans h₂.symm)

private lemma Contrast.right_card (r : Contrast G H u x a b c d) :
    (nbr G (shell G x)ᶜ b).card = (nbr H (shell H x)ᶜ d).card := by
  have h₁ := total_neighbors G (shell G x) b
  have h₂ := total_neighbors H (shell H x) d
  rw [r.low,← r.left.side_degree,r.left.shell_degree,r.edge,
    ← r.right.shell_degree,r.right.side_degree] at h₁
  exact Nat.add_left_cancel (h₁.trans h₂.symm)

private lemma Aligned.contrast (h : Aligned G H σ U u x) (r : PairRoot G u x a b)
    (ha : (G.neighborSet b).ncard < (G.neighborSet a).ncard) :
    ∃ c d, Contrast G H u x a b c d := by
  have h₁ := total_neighbors G (shell G x) a
  have h₂ := total_neighbors G (shell G x) b
  rw [r.side_degree] at h₁
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nbr G (shell G x)ᶜ a).card by omega)
  obtain ⟨f,hf⟩ := h.full_star ⟨_,(mem_filter.mp hi).1⟩
  have s := r.partner h hf
  have he := hf.1.adj _ r.in_shell _ r.rev.in_shell
  have hv := s.either_degree h.flip hf.inverse
  have hw := s.rev.either_degree h.flip hf.inverse
  rw [f.symm_apply_apply] at hv hw
  rcases hv with h₃|h₃
  · exact ⟨_,_,r,s,h₃.symm,(hw.resolve_right (by omega)).symm,ha,he⟩
  exact ⟨_,_,r,s.rev,h₃.symm,(hw.resolve_left (by omega)).symm,ha,he.trans (H.adj_comm ..)⟩

private lemma Contrast.larger (r : Contrast G H u x a b c d)
    (ha : (G.neighborSet b).ncard + 2 ≤ (G.neighborSet a).ncard) :
    2 ≤ (nbr G (shell G x)ᶜ a).card := by
  have h₁ := total_neighbors G (shell G x) a
  have h₂ := total_neighbors G (shell G x) b
  rw [r.left.side_degree] at h₁
  omega

private lemma Aligned.all_pair (h : Aligned G H σ U u x) (r : Contrast G H u x a b c d)
    (ha : (G.neighborSet b).ncard + 2 ≤ (G.neighborSet a).ncard) :
    BothPoll G U a b H U c d := by
  have ha' : (H.neighborSet d).ncard + 2 ≤ (H.neighborSet c).ncard := by
    rwa [← r.low,← r.high]
  intro K S i j _ hn ht hl
  exact count_both ht hl (fun _ hp he hs hl =>
    h.sort r ⟨hp,fun hh => (show _ < U.card from he.symm ▸ hn).not_ge (card_le_card hh)⟩
      hs hl (.inr ha))
    (fun _ hp he hs hl =>
      h.flip.sort r.rev ⟨hp,fun hh => (show _ < U.card from he.symm ▸ hn).not_ge
        (card_le_card hh)⟩ hs hl (.inr ha'))

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Aligned.pair_up (h : Aligned G H σ U u x) (r : PairRoot G u x a b)
    (s : PairRoot H u x c d) (he : G.Adj a b ↔ H.Adj c d)
    (ho : OrderedIso G U a b H U c d) : Nonempty (G ≃g H) := by
  have r' : Stand G U u x a b := ⟨r,h.part⟩
  have s' : Stand H U u x c d := ⟨s,h.part⟩
  obtain ⟨f,hf,ha,hb⟩ := ho
  exact r'.up s' (K := G) (J := H) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    he ⟨f,hf,.inl ⟨ha,hb⟩⟩

private lemma Aligned.spread (h : Aligned G H σ U u x) (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (r : PairRoot G u x a b) (hc : Robust G u)
    (hgap : (G.neighborSet b).ncard + 2 ≤ (G.neighborSet a).ncard) :
    Nonempty (G ≃g H) := by
  obtain ⟨c,d,k⟩ := h.contrast r (by omega)
  have s := k.right
  have r' : Stand G U u x a b := ⟨r,h.part⟩
  have s' : Stand H U u x c d := ⟨s,h.part⟩
  have ha := k.larger hgap
  by_cases hb : 2 ≤ (nbr G (shell G x)ᶜ b).card
  · exact h.heavy hm hm' r hc ha hb
  have hb' : (nbr G (shell G x)ᶜ b).card ≤ 1 := by omega
  have hc' := h.robust hc
  by_contra hn
  have hl := h.remains hm hc r.degree hn
  have hl' := h.flip.remains hm' hc' s.degree (fun ⟨e⟩ => hn ⟨e.symm⟩)
  obtain ⟨hp,hq⟩ := h.one_set r' s' hl hl' ha hb' (ha.trans k.left_card.le)
    (k.right_card.ge.trans hb')
  have hpoll : Poll G U a b H U c d := ⟨rfl,k.edge,h.all_pair k hgap,hp,hq⟩
  exact hn (h.pair_up r s k.edge (hpoll.recover (r'.network hc) (s'.network hc') hm hm'))

/-- A leaf on a two-connected graph, where its support has two other
neighbors and their degrees differ by at least two. -/
theorem spread_pair_reconstruction (hn : 5 ≤ Fintype.card V)
    (hd : SameDeck G H) (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (hu : (G.neighborSet u).ncard = 1) (hx : G.Adj u x)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (ht : (G.neighborSet x).ncard = 3)
    (hc : ∀ v ≠ u, (G.induce {i | i ≠ u ∧ i ≠ v}).Connected)
    (hs : ∃ a ≠ u, ∃ b ≠ u, G.Adj x a ∧ G.Adj x b ∧
      (G.neighborSet b).ncard + 2 ≤ (G.neighborSet a).ncard) :
    Nonempty (G ≃g H) := by
  obtain ⟨_,h⟩ := match_deck (by omega) hd
  obtain ⟨z,hz⟩ := exists_parent hu
  have he := (hz x).mp hx
  subst z
  obtain ⟨_,_,⟨e⟩,ha⟩ := h.pin_support hz hmin
  obtain ⟨a,ha',b,hb',h₁,h₂,hgap⟩ := hs
  have hab : a ≠ b := by rintro rfl; omega
  have hsub : ({a,b} : Finset V) ⊆ pins G u x := insert_subset (pins_mem.mpr ⟨ha',h₁⟩)
    (singleton_subset_iff.mpr (pins_mem.mpr ⟨hb',h₂⟩))
  have r : PairRoot G u x a b :=
    ⟨hz,hab,(eq_of_subset_of_card_le hsub (by rw [hz.pins_card ht,card_pair hab])).symm⟩
  have hc' : Robust G u := by
    intro v hv
    apply connected_linked
    have h₁ := hc v hv
    rwa [outside_connected] at h₁
  obtain ⟨k⟩ := ha.spread hm (fun h => hm' (b1_minor_of_embedding e.toEmbedding h)) r hc' hgap
  exact ⟨k.trans e⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

variable {M N M' N' : (V ≃ V) → Prop}

private def fixesAt (M : (V ≃ V) → Prop) (P : Finset V) (e : V ≃ V) :=
  fun f => M f ∧ ∀ i ∈ P, f i = e i

omit [Fintype V] in
private lemma Uses.extra (h : Uses S T M) (P : Finset V) (e : V ≃ V) :
    Uses (S ∪ P) (T ∪ P.image e) (fixesAt M P e) := by
  constructor
  · rintro f ⟨hf,he⟩
    rw [image_union]
    refine union_subset_union (h.into _ hf) ?_
    intro i hi
    obtain ⟨i,hp,rfl⟩ := mem_image.mp (show _ ∈ P.image f from hi)
    exact mem_image.mpr ⟨i,hp,(he _ hp).symm⟩
  intro f g he
  have h₁ := h.same _ _ fun i hi => he i (mem_union_left _ hi)
  exact and_congr h₁ (forall_congr' fun i => forall_congr' fun hi => by
    rw [he i (mem_union_right _ hi)])

private lemma Uses.fix_many (h : Uses S T M) (hd : Disjoint P S) (he : Disjoint (P.image e) T) :
    tally M = Sᶜ.card.descFactorial P.card * tally (fixesAt M P e) := by
  induction P using Finset.induction_on with
  | empty =>
    have h₀ : fixesAt M ∅ e = M := by funext f; simp [fixesAt]
    simp [h₀]
  | @insert i P hi ih =>
    rw [disjoint_insert_left] at hd
    rw [image_insert,disjoint_insert_left] at he
    have h₁ := ih hd.2 he.2
    have h₂ := (h.extra P e).weight (show i ∉ S ∪ P by simp [hd.1,hi])
      (show e i ∉ T ∪ P.image e by simp [he.1,hi])
    have h₃ : fixesAt M (insert i P) e = (fun f => fixesAt M P e f ∧ f i = e i) := by
      funext f
      apply propext
      simp only [fixesAt,forall_mem_insert]
      tauto
    have h₄ : (S ∪ P)ᶜ.card = Sᶜ.card - P.card := by
      rw [card_compl,card_compl,card_union_of_disjoint hd.2.symm,Nat.sub_sub]
    rw [h₄] at h₂
    rw [h₁,h₂,h₃,card_insert_of_notMem hi,Nat.descFactorial_succ]
    ac_rfl

private def partialCount (P : Finset V) (N : (V ≃ V) → Prop) :=
  ∑ t : P → V, if ∃ e, N e ∧ (fun i : P => e i) = t then 1 else (0 : ℕ)

private lemma Uses.independent (h : Uses S T M) (k : Uses P Q N)
    (hd : Disjoint P S) (ht : Disjoint Q T) :
    Sᶜ.card.descFactorial P.card * tally (fun f => M f ∧ N f) =
      partialCount P N * tally M := by
  unfold partialCount
  rw [← tally_fiber (fun f => M f ∧ N f) (fun f => fun i : P => f i),mul_sum,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  split
  · rename_i hv
    obtain ⟨e,he,rfl⟩ := hv
    have h₁ : (fun f => (M f ∧ N f) ∧ (fun i : P => f i) = fun i : P => e i) =
        fixesAt M P e := by
      funext f
      apply propext
      constructor
      · rintro ⟨⟨hm,_⟩,hh⟩
        exact ⟨hm,fun i hi => congrFun hh ⟨i,hi⟩⟩
      rintro ⟨hm,hh⟩
      exact ⟨⟨hm,(k.same f e hh).mpr he⟩,funext fun i => hh i i.2⟩
    rw [h₁,one_mul]
    exact (h.fix_many hd (ht.mono_left (k.into _ he))).symm
  rename_i hn
  rw [zero_mul]
  exact mul_eq_zero_of_right _ (sum_eq_zero fun f _ =>
    if_neg fun hf => hn ⟨f,hf.1.2,hf.2⟩)

private lemma uses_true (V : Type) :
    Uses (∅ : Finset V) ∅ (fun _ => True) :=
  ⟨by simp,by simp⟩

private lemma tally_possible (h : M f) : 0 < tally M := by
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨f,mem_univ _,?_⟩
  rw [if_pos h]; decide

private lemma Uses.same_partial (h : Uses P Q N) (h' : Uses P B N') (he : tally N = tally N') :
    partialCount P N = partialCount P N' := by
  have h₁ := (uses_true V).independent h (disjoint_empty_right _) (disjoint_empty_right _)
  have h₂ := (uses_true V).independent h' (disjoint_empty_right _) (disjoint_empty_right _)
  simp only [true_and] at h₁ h₂
  rw [he] at h₁
  exact Nat.eq_of_mul_eq_mul_right (tally_possible (M := fun _ : V ≃ V => True)
    (f := Equiv.refl _) trivial) (h₁.symm.trans h₂)

private lemma Uses.dual (h : Uses S T M) (k : Uses P Q N) (h' : Uses S A M')
    (k' : Uses P B N') (hd : Disjoint P S) (ht : Disjoint Q T)
    (ht' : Disjoint B A) (he : tally N = tally N') (he' : tally M = tally M') :
    tally (fun f => M f ∧ N f) = tally (fun f => M' f ∧ N' f) := by
  have h₁ := h.independent k hd ht
  rw [he',k.same_partial k' he] at h₁
  have h₂ : P ⊆ Sᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp hd hi)
  exact Nat.eq_of_mul_eq_mul_left (Nat.descFactorial_pos.mpr (card_le_card h₂))
    (h₁.trans (h'.independent k' hd ht').symm)

private lemma Uses.isolate (h : Uses S T M) (k : Uses P Q N) (h' : Uses S A M')
    (k' : Uses P B N') (hd : Disjoint P S) (ht : Disjoint Q T)
    (ht' : Disjoint B A) (he : tally N = tally N') (ht₀ : N e)
    (hh : tally (fun f => M f ∧ N f) = tally (fun f => M' f ∧ N' f)) :
    tally M = tally M' := by
  have h₁ := h.independent k hd ht
  have h₂ := h'.independent k' hd ht'
  rw [hh,h₂,← k.same_partial k' he] at h₁
  have h₀ : 0 < partialCount P N := by
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨fun i : P => e i,mem_univ _,?_⟩
    split
    · decide
    rename_i hn
    exact (hn ⟨e,ht₀,rfl⟩).elim
  exact Nat.eq_of_mul_eq_mul_left h₀ h₁.symm

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

/-- A probe in a part joined to the rest at a specified vertex. The image
of the specified vertex is known, so the counted permutation is constrained
only on the part away from it. -/
private def EdgePart (K : SimpleGraph V) (P : Finset V) (i : V)
    (G : SimpleGraph V) (L : Finset V) (z : V) :=
  fun f : V ≃ V => CopyPart K P G f ∧ (∀ j ∈ P, f j ∈ L) ∧
    ∀ j ∈ P, (K.Adj j i ↔ G.Adj (f j) z)

private lemma EdgePart.congr (h : EdgePart K P i G L z f)
    (he : ∀ j ∈ P, f j = g j) : EdgePart K P i G L z g := by
  refine ⟨?_,fun _ hi => (he _ hi) ▸ h.2.1 _ hi,fun _ hi => ?_⟩
  · intro i hi j hj
    rw [← he _ hi,← he _ hj]
    exact h.1 _ hi _ hj
  rw [← he _ hi]
  exact h.2.2 _ hi

private lemma edge_uses (K : SimpleGraph V) (P : Finset V) (i : V)
    (G : SimpleGraph V) (L : Finset V) (z : V) :
    Uses P L (EdgePart K P i G L z) := by
  refine ⟨?_,fun _ _ he => ⟨fun h => h.congr he,fun h => h.congr fun _ hi => (he _ hi).symm⟩⟩
  intro f h j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  exact h.2.1 _ hk

private lemma Uses.mark {M : (V ≃ V) → Prop} (h : Uses P L M) (ha : a ∈ P) (c : V) :
    Uses P L (pointed M a c) :=
  ⟨fun _ h₁ => h.into _ h₁.1,fun _ _ he =>
    and_congr (h.same _ _ he) (by rw [he _ ha])⟩

private lemma EdgePart.ident (G : SimpleGraph V) (P : Finset V) (z : V) :
    EdgePart G P z G P z (Equiv.refl _) := ⟨fun _ _ _ _ => Iff.rfl,fun _ h => h,fun _ _ => Iff.rfl⟩

private lemma Moves.minus (h : Moves G (insert z L) H (insert w R) f)
    (hz : z ∉ L) (hw : w ∉ R) (hf : f z = w) : Moves G L H R f := by
  have hh := h.erase hf
  rwa [erase_insert hz,erase_insert hw] at hh

private lemma EdgePart.shift (h : EdgePart K P i G L z f)
    (he : Moves G (insert z L) H (insert w R) e) (hl : Moves G L H R e) (hz : e z = w) :
    EdgePart K P i H R w (f.trans e) := by
  refine ⟨fun _ hi _ hj => (h.1 _ hi _ hj).trans (hl.adj _ (h.2.1 _ hi) _ (h.2.1 _ hj)),
    fun _ hi => (hl.mem _).mp (h.2.1 _ hi),?_⟩
  intro j hj
  rw [← hz]
  exact (h.2.2 _ hj).trans (he.adj _ (mem_insert_of_mem (h.2.1 _ hj)) _ (mem_insert_self _ _))

private lemma EdgePart.union (h : EdgePart K P i G L z f) (hs : CopyPart K S G f)
    (hin : ∀ j ∈ S, f j ∈ T) (he : f i = z)
    (hc : ∀ j ∈ P, ∀ k ∈ S, k ≠ i → ¬ K.Adj j k)
    (hd : ∀ j ∈ L, ∀ k ∈ T, k ≠ z → ¬ G.Adj j k) :
    CopyPart K (S ∪ P) G f := by
  have hcross (j) (hj : j ∈ P) (k) (hk : k ∈ S) :
      K.Adj j k ↔ G.Adj (f j) (f k) := by
    by_cases hki : k = i
    · rw [hki,he]; exact h.2.2 _ hj
    exact iff_of_false (hc _ hj _ hk hki) (hd _ (h.2.1 _ hj) _ (hin _ hk)
      (fun ht => hki (f.injective (ht.trans he.symm))))
  intro j hj k hk
  rcases mem_union.mp hj with hj|hj <;> rcases mem_union.mp hk with hk|hk
  · exact hs _ hj _ hk
  · rw [K.adj_comm,G.adj_comm]; exact hcross _ hk _ hj
  · exact hcross _ hj _ hk
  exact h.1 _ hj _ hk

private lemma EdgePart.from_copy (h : CopyPart K (S ∪ P) G f) (hi : i ∈ S) (he : f i = z)
    (hin : ∀ j ∈ P, f j ∈ L) : EdgePart K P i G L z f :=
  ⟨fun _ hj _ hk => h _ (mem_union_right _ hj) _ (mem_union_right _ hk),hin,
    fun _ hj => he ▸ h _ (mem_union_right _ hj) _ (mem_union_left _ hi)⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Moves.edge_post (h : Moves G (insert z L) H (insert w R) e)
    (hz : z ∉ L) (hw : w ∉ R) (he : e z = w) (K : SimpleGraph V)
    (P : Finset V) (i : V) :
    tally (EdgePart K P i G L z) = tally (EdgePart K P i H R w) := by
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun f => f.trans e,fun f => f.trans e.symm,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro f
  have hl := h.minus hz hw he
  refine ⟨fun hf => hf.shift h hl he,fun hf => ?_⟩
  have hh : EdgePart K P i G L z (E.symm (E f)) := hf.shift h.inverse hl.inverse
    (e.symm_apply_eq.mpr he.symm)
  rwa [E.symm_apply_apply] at hh

private lemma OrderedIso.weighted (h : OrderedIso G (insert z L) a z H (insert w R) c w)
    (hz : z ∉ L) (hw : w ∉ R) :
    tally (pointed (EdgePart G L z G L z) a a) =
      tally (pointed (EdgePart G L z H R w) a c) := by
  obtain ⟨e,he,ha,hz'⟩ := h
  let E : (V ≃ V) ≃ (V ≃ V) :=
    ⟨fun f => f.trans e,fun f => f.trans e.symm,by intro; ext; simp,by intro; ext; simp⟩
  apply tally_equiv E
  intro f
  have hl := he.minus hz hw hz'
  refine ⟨fun hf => ⟨hf.1.shift he hl hz',(congrArg e hf.2).trans ha⟩,fun hf => ?_⟩
  have hh : EdgePart G L z G L z (E.symm (E f)) := hf.1.shift he.inverse hl.inverse
    (e.symm_apply_eq.mpr hz'.symm)
  rw [E.symm_apply_apply] at hh
  exact ⟨hh,e.injective (hf.2.trans ha.symm)⟩

private lemma OrderedIso.without (h : OrderedIso G (insert z L) a z H (insert w R) c w)
    (hz : z ∉ L) (hw : w ∉ R) (ha : a ≠ z) (hc : c ≠ w)
    (K : SimpleGraph V) (P : Finset V) (i : V) :
    tally (EdgePart K P i G (L.erase a) z) = tally (EdgePart K P i H (R.erase c) w) := by
  obtain ⟨e,he,ha',hz'⟩ := h
  have hr := he.erase ha'
  rw [erase_insert_of_ne ha.symm,erase_insert_of_ne hc.symm] at hr
  exact hr.edge_post (fun h => hz (mem_erase.mp h).2) (fun h => hw (mem_erase.mp h).2)
    hz' K P i

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

private lemma Divide.closed_side (h : Divide G U L R a b z) (hi : i ∈ L) (hj : j ∈ U)
    (he : G.Adj i j) : j ∈ insert z L := by
  by_cases hz : j = z
  · exact mem_insert.mpr (.inl hz)
  exact mem_insert_of_mem (h.left.2 i hi j (mem_erase.mpr ⟨hz,hj⟩) he)

private lemma Divide.side (h : Divide G U L R a b z) : insert z L ⊆ U :=
  insert_subset h.mid h.in_left

private lemma Divide.cover_left (h : Divide G U L R a b z) : U \ R = insert z L := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_insert.mpr ((h.all _ hi).imp_right fun hv => hv.resolve_right hn)
  intro hi
  exact mem_sdiff.mpr ⟨h.side hi,disjoint_left.mp h.exclusive hi⟩

private lemma Divide.subset_right (h : Divide G U L R a b z) (hs : S ⊆ U) :
    S \ R ⊆ insert z L := by
  rw [← h.cover_left]
  exact sdiff_subset_sdiff hs (Finset.Subset.refl _)

private lemma Divide.whole (h : Divide G U L R a b z) : insert z R ∪ L = U := by
  refine Finset.Subset.antisymm (union_subset h.rev.side h.in_left) ?_
  intro i hi
  rcases h.all _ hi with he|hi|hi
  · exact mem_union_left _ (mem_insert.mpr (.inl he))
  · exact mem_union_right _ hi
  exact mem_union_left _ (mem_insert_of_mem hi)

private lemma Divide.link (h : Divide G U L R a b z) (hl : Linked G U) : Linked G (insert z L) := by
  rw [← h.cover_left]
  exact hl.remainder h.mid h.right

private lemma Divide.shrink (h : Divide G U L R a b z) (r : Network G U a b) :
    Run G (innerPair (insert z L) a z) a z := by
  have ha : a ∈ insert z L := mem_insert_of_mem h.start
  have hz : z ∈ insert z L := mem_insert_self _ _
  refine ⟨h.at_left.2,fun hv => (inner_iff.mp hv).2.1 rfl,fun hv =>
    (inner_iff.mp hv).2.2 rfl,?_⟩
  rw [fullPair.mk ha hz]
  intro S hs hn w hw hw'
  have h₁ (i) (hi : i ∈ S) : i ∈ L :=
    (mem_insert.mp (inner_iff.mp (hs hi)).1).resolve_left (inner_iff.mp (hs hi)).2.2
  have h₂ : S ⊆ innerPair U a b := fun i hi => inner_iff.mpr
    ⟨h.in_left (h₁ i hi),(inner_iff.mp (hs hi)).2.1,
      fun he => h.not_left (he ▸ h₁ i hi)⟩
  have hv := r.run.out _ h₂ hn w
  rw [fullPair.mk r.start r.finish] at hv
  obtain ⟨i,hi,j,hj,hj',hj'',he⟩ := hv (h.side hw) hw'
  exact ⟨_,hi,_,h.closed_side (h₁ i hi) hj he,hj',hj'',he⟩

private lemma Network.run_clean (r : Network G U a b) : CleanRun G U a b := by
  intro z hz ha hb P hP hn
  have h := r.run.pure (K := G) (fun _ _ _ _ => Iff.rfl) (inner_iff.mpr ⟨hz,ha,hb⟩)
    (S := P)
  rw [fullPair.mk r.start r.finish] at h
  exact h hP hn

private lemma Divide.network (h : Divide G U L R a b z) (r : Network G U a b) (hl : Linked G U) :
    Network G (insert z L) a z := by
  refine ⟨mem_insert_of_mem h.start,mem_insert_self _ _,h.shrink r,?_⟩
  obtain ⟨E,hE,ha,hb,hD,i,hi,he⟩ := r.ext
  have hz : z ∉ E := fun hv => disjoint_left.mp hD hv
    (inner_iff.mpr ⟨h.mid,h.at_left.2.symm,h.rev.at_left.2.symm⟩)
  have hr := h.rev.start_side r.rev.run_clean
  have h₁ : Linked G (E ∪ R) := by
    have h₂ := (hE.insert_vertex hi he).join_at hr (mem_insert_self _ _) h.finish
    rwa [insert_union,insert_eq_of_mem (mem_union_right _ h.finish)] at h₂
  obtain ⟨j,hj,k,hk,hk',hjk⟩ := hl.out h.rev.in_left h.finish h.mid h.rev.away
  have hkz : k = z := (mem_insert.mp (h.rev.closed_side hj hk hjk)).resolve_right hk'
  refine ⟨E ∪ R,h₁,mem_union_left _ ha,fun h' =>
    (mem_union.mp h').elim hz h.rev.away,?_,_,mem_union_right _ hj,hkz ▸ hjk⟩
  refine disjoint_right.mpr fun t ht hv' => ?_
  obtain ⟨ht,ht',ht''⟩ := inner_iff.mp ht
  have hv := (mem_insert.mp ht).resolve_left ht''
  rcases mem_union.mp hv' with hte|htr
  · exact disjoint_left.mp hD hte (inner_iff.mpr
      ⟨h.in_left hv,ht',fun he => h.not_left (he ▸ hv)⟩)
  exact disjoint_left.mp h.sep hv htr

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

/-- The first block viewed from an end with at least two neighbors. -/
private structure HeadBlock (G : SimpleGraph V) (U L R : Finset V) (a b z : V) : Prop where
  cut : FirstCut G U L R a b z
  net : Network G U a b
  link : Linked G U
  high : 2 ≤ (nbr G U a).card

private lemma HeadBlock.div (r : HeadBlock G U L R a b z) : Divide G U L R a b z := r.cut.toDivide

private lemma HeadBlock.beginning (r : HeadBlock G U L R a b z) : Network G (insert z L) a z :=
  r.div.network r.net r.link

private lemma HeadBlock.rest (r : HeadBlock G U L R a b z) : Network G (insert z R) z b :=
  (r.div.rev.network r.net.rev r.link).rev

private lemma HeadBlock.deg (r : HeadBlock G U L R a b z) : 2 ≤ (nbr G (insert z L) a).card := by
  refine r.high.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨r.div.closed_side r.div.start hi he,he⟩

private lemma HeadBlock.before (r : HeadBlock G U L R a b z) (hi : i ∈ L) (ha : i ≠ a) :
    ∃ P ⊆ (insert z L).erase i, Linked G P ∧ a ∈ P ∧ z ∈ P := by
  have hn : ¬ Between G U i a b := fun h => ha (r.cut.front i hi h)
  unfold Between at hn
  push Not at hn
  obtain ⟨S,hs,hl,ha,hb,hi⟩ := hn
  have hz := r.div.pass _ hs hl ha hb
  exact ⟨S \ R,fun _ h => mem_erase.mpr
    ⟨fun e => hi (e ▸ (mem_sdiff.mp h).1),r.div.subset_right hs h⟩,
    r.div.right.trim hs hl hz,mem_sdiff.mpr ⟨ha,r.div.rev.not_left⟩,
    mem_sdiff.mpr ⟨hz,r.div.rev.away⟩⟩

private lemma HeadBlock.thick (r : HeadBlock G U L R a b z) : Thick G (insert z L) := by
  have s := r.beginning
  have hz : 2 ≤ (nbr G (insert z L) z).card := by
    have hn : (innerPair (insert z L) a z).Nonempty := by
      obtain ⟨i,hi,hiz⟩ := exists_mem_ne r.deg z
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact ⟨i,inner_iff.mpr ⟨hi,he.ne',hiz⟩⟩
    obtain ⟨i,hi,hiz⟩ := s.run.rev.left_door hn
    obtain ⟨hi,h₁,h₂⟩ := inner_iff.mp hi
    obtain ⟨P,hP,hp,ha,hz⟩ := r.before ((mem_insert.mp hi).resolve_left h₂) h₁
    obtain ⟨v,hv,w,hw,_,he⟩ := hp.out (singleton_subset_iff.mpr hz) (mem_singleton_self _)
      ha (fun h => s.ne (mem_singleton.mp h))
    exact at_least_two (mem_erase.mp (hP hw)).2 hi (mem_erase.mp (hP hw)).1
      (mem_singleton.mp hv ▸ he) hiz.symm
  intro i hi
  by_cases ha : i = a
  · rw [ha]; exact r.deg
  by_cases h : i = z
  · rw [h]; exact hz
  have hh := s.run.degree (inner_iff.mpr ⟨hi,ha,h⟩)
  rw [fullPair.mk s.start s.finish] at hh
  exact hh

private lemma CleanRun.whole (h : CleanRun G U a b) (hi : i ∈ U) (ha : i ≠ a)
    (hb : i ≠ b) (hs : S ⊆ U.erase i) (hl : Linked G S) (h₁ : a ∈ S) (h₂ : b ∈ S) :
    Linked G (U.erase i) := by
  obtain ⟨P,hP,hP',hp⟩ := component_at G (hs h₁)
  have hv := hl.within hp hs h₁ hP
  have he : U.erase i = P := by
    refine Finset.Subset.antisymm ?_ hp.1
    intro v hv'
    by_contra hn
    rcases h _ hi ha hb _ hp.inverse ⟨_,mem_sdiff.mpr ⟨hv',hn⟩⟩ with h'|h'
    · exact (mem_sdiff.mp h').2 hP
    exact (mem_sdiff.mp h').2 (hv h₂)
  rwa [he]

private lemma HeadBlock.robust (r : HeadBlock G U L R a b z) (hi : i ∈ insert z L) (ha : i ≠ a) :
    Linked G ((insert z L).erase i) := by
  by_cases hz : i = z
  · rw [hz,erase_insert r.div.away]; exact r.cut.conn
  obtain ⟨P,hP,hp,h₁,h₂⟩ := r.before ((mem_insert.mp hi).resolve_left hz) ha
  exact r.beginning.run_clean.whole hi ha hz hP hp h₁ h₂

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

private lemma HeadBlock.inside (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hf : Passage G (insert z L) H T a a c c f) :
    (insert z L).image f ⊆ insert w X := by
  let i := f.symm w
  have hi : i ≠ a := fun he => s.div.at_left.2
    (hf.left.symm.trans (f.symm_apply_eq.mp he).symm)
  have ha := mem_erase.mpr ⟨hi.symm,r.beginning.start⟩
  have hl : Linked G ((insert z L).erase i) := by
    by_cases h : i ∈ insert z L
    · exact r.robust h hi
    rw [erase_eq_of_notMem h]
    exact r.div.link r.link
  have hs := erase_subset i (insert z L)
  have h₁ : ((insert z L).erase i).image f ⊆ T.erase w := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hk).1 (f.eq_symm_apply.mpr h),hf.sub _ (hs hk)⟩
  have h₂ := (hf.along hs hl).within s.div.left h₁ (hf.left ▸ mem_image_of_mem f ha) s.div.start
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  by_cases h : f k = w
  · exact mem_insert.mpr (.inl h)
  exact mem_insert_of_mem (h₂ (mem_image_of_mem _ (mem_erase.mpr
    ⟨fun e => h (f.eq_symm_apply.mp e),hk⟩)))

private lemma HeadBlock.size [Fintype V] (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hp : OnePoll G (U.erase b) a H (T.erase d) c) :
    L.card ≤ X.card := by
  have hs : insert z L ⊆ U.erase b := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp r.div.exclusive hi (e.symm ▸ r.div.finish),
      r.div.side hi⟩
  have hn : 1 < (insert z L).card := one_lt_card.mpr
    ⟨_,r.beginning.start,_,r.beginning.finish,r.beginning.ne⟩
  have ht : SafePair G (insert z L) a a :=
    ⟨r.beginning.start,r.beginning.start,fun _ hi _ _ => r.thick _ hi⟩
  have hh := pass_positive (Passage.ident G a a hs)
  rw [hp _ _ _ hn (card_le_card hs) ht (r.div.link r.link)] at hh
  obtain ⟨f,hf⟩ := count_pos hh
  have he := card_le_card (r.inside s (hf.enlarge (erase_subset _ _)))
  rw [card_image_of_injective _ f.injective,card_insert_of_notMem r.div.away,
    card_insert_of_notMem s.div.away] at he
  omega

private lemma HeadBlock.forced (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hsize : L.card = X.card) (hs : insert z L ⊆ S) (hf : CopyPart G S H f)
    (hsub : ∀ i ∈ S, f i ∈ T) (ha : f a = c)
    (hi : i ∈ S) (hi' : i ∉ insert z L) (he : G.Adj z i) :
    Moves G (insert z L) H (insert w X) f ∧ f z = w := by
  have h : Passage G (insert z L) H T a a c c f :=
    ⟨fun _ hi _ hj => hf _ (hs hi) _ (hs hj),fun _ hi => hsub _ (hs hi),ha,ha⟩
  have h₁ := eq_of_subset_of_card_le (r.inside s h)
    (by rw [card_image_of_injective _ f.injective,card_insert_of_notMem r.div.away,
      card_insert_of_notMem s.div.away,hsize])
  have h₂ : Moves G (insert z L) H (insert w X) f := h₁ ▸ h.copy.image
  refine ⟨h₂,?_⟩
  by_contra hn
  have hx := (mem_insert.mp ((h₂.mem _).mp r.beginning.finish)).resolve_left hn
  have h₃ := (hf _ (hs r.beginning.finish) _ hi).mp he
  exact hi' ((h₂.mem _).mpr (s.div.closed_side hx (hsub _ hi) h₃))

private lemma HeadBlock.tip (r : HeadBlock G U L R a b z) (hp : P ⊆ insert z R) (hl : Linked G P)
    (hz : z ∈ P) (hn : 1 < P.card) :
    ∃ i ∈ P, i ∉ insert z L ∧ G.Adj z i := by
  obtain ⟨i,hi,hne⟩ := exists_mem_ne hn z
  obtain ⟨j,hj,k,hk,hk',he⟩ := hl.out (singleton_subset_iff.mpr hz) (mem_singleton_self _)
    hi (fun h => hne (mem_singleton.mp h))
  exact ⟨k,hk,disjoint_right.mp r.div.exclusive ((mem_insert.mp (hp hk)).resolve_left
    fun e => hk' (mem_singleton.mpr e)),mem_singleton.mp hj ▸ he⟩

private lemma Divide.nocross (h : Divide G U L R a b z) (hi : i ∈ L)
    (hj : j ∈ insert z R) (hne : j ≠ z) : ¬ G.Adj i j :=
  h.no_edge hi ((mem_insert.mp hj).resolve_left hne)

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

private lemma HeadBlock.clear (r : HeadBlock G U L R a b z) : Disjoint L (insert z R) :=
  r.div.rev.exclusive.symm

private lemma HeadBlock.core (r : HeadBlock G U L R a b z) :
    insert z L ⊆ U.erase b := by
  intro i hi
  exact mem_erase.mpr ⟨fun e => disjoint_left.mp r.div.exclusive hi (e.symm ▸ r.div.finish),
      r.div.side hi⟩

private lemma HeadBlock.together (r : HeadBlock G U L R a b z)
    (hz : z ∈ P) (hl : Linked G P) : Linked G (P ∪ L) := by
  have ht := hl.join_at (r.div.link r.link) hz (mem_insert_self _ _)
  rwa [union_insert,insert_eq_of_mem (mem_union_left L hz)] at ht

private lemma HeadBlock.step_pair (r : HeadBlock G U L R a b z) (_hp : P ⊆ insert z R)
    (_hl : Linked G P) (ht : SafePair G P z b) :
    SafePair G (P ∪ L) a b := by
  have hs : insert z L ⊆ P ∪ L := insert_subset (mem_union_left _ ht.1) subset_union_right
  refine ⟨mem_union_right _ r.div.start,mem_union_left _ ht.2.1,?_⟩
  intro i hi _ hb
  by_cases h : i ∈ insert z L
  · exact (r.thick _ h).trans (card_le_card (nbr_le _ _ hs))
  have h₁ := not_or.mp (mt mem_insert.mpr h)
  exact (ht.2.2 _ ((mem_union.mp hi).resolve_right h₁.2) h₁.1 hb).trans
    (card_le_card (nbr_le _ _ subset_union_left))

private lemma HeadBlock.strict (r : HeadBlock G U L R a b z) (hp : P ⊂ insert z R) : P ∪ L ⊂ U :=
  ⟨union_subset (hp.1.trans r.div.rev.side) r.div.in_left,fun he => hp.2 fun _ hi =>
    (mem_union.mp (he (r.div.rev.side hi))).resolve_right (disjoint_right.mp r.clear hi)⟩

private lemma HeadBlock.factor (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hsize : L.card = X.card) (hp : P ⊆ insert z R) (hl : Linked G P) (hz : z ∈ P)
    (hn : 1 < P.card) (h : Passage G (P ∪ L) H T a j c k f) :
    Passage G P H (insert w Y) z z w w f ∧ pointed (EdgePart G L z H X w) a c f := by
  obtain ⟨i,hi,hi',he⟩ := r.tip hp hl hz hn
  have hs : insert z L ⊆ P ∪ L := insert_subset (mem_union_left _ hz) subset_union_right
  obtain ⟨hm,hz'⟩ := r.forced s hsize hs h.copy h.sub h.left (mem_union_left _ hi) hi' he
  have hh := hm.minus r.div.away s.div.away hz'
  refine ⟨⟨(h.part subset_union_left).copy,?_,hz',hz'⟩,
    EdgePart.from_copy h.copy hz hz' (fun _ hi => (hh.mem _).mp hi),h.left⟩
  intro j hj
  rw [← s.div.rev.cover_left]
  exact mem_sdiff.mpr ⟨h.sub _ (mem_union_left _ hj),fun h' =>
    disjoint_right.mp r.clear (hp hj) ((hh.mem _).mpr h')⟩

private lemma HeadBlock.restore (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hp : P ⊆ insert z R)
    (h : Passage G P H (insert w Y) z j w k f)
    (h' : pointed (EdgePart G L z H X w) a c f) :
    Passage G (P ∪ L) H T a j c k f := by
  have hf := h'.1.union h.copy h.sub h.left
    (fun _ hi _ hj => r.div.nocross hi (hp hj)) (fun _ hi _ hj => s.div.nocross hi hj)
  refine ⟨hf,?_,h'.2,h.right⟩
  intro i hi
  exact (mem_union.mp hi).elim (fun h' => s.div.rev.side (h.sub _ h'))
    (fun hi => s.div.in_left (h'.1.2.1 _ hi))

private lemma HeadBlock.both (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hsize : L.card = X.card) (hp : P ⊆ insert z R) (hl : Linked G P)
    (hz : z ∈ P) (hb : b ∈ P) :
    Passage G (P ∪ L) H T a b c d = fun f =>
      Passage G P H (insert w Y) z b w d f ∧ pointed (EdgePart G L z H X w) a c f := by
  funext f
  apply propext
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := r.factor s hsize hp hl hz (one_lt_card.mpr ⟨_,hz,_,hb,r.rest.ne⟩) h
    exact ⟨⟨h₁.copy,h₁.sub,h₁.left,h.right⟩,h₂⟩
  rintro ⟨h,h'⟩
  exact r.restore s hp h h'

private lemma HeadBlock.one (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hsize : L.card = X.card) (hp : P ⊆ insert z R) (hl : Linked G P)
    (hz : z ∈ P) (hn : 1 < P.card) :
    Passage G (P ∪ L) H (T.erase d) a a c c = fun f =>
      Passage G P H ((insert w Y).erase d) z z w w f ∧ pointed (EdgePart G L z H X w) a c f := by
  funext f
  apply propext
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := r.factor s hsize hp hl hz hn (h.enlarge (erase_subset _ _))
    exact ⟨⟨h₁.copy,fun _ hi => mem_erase.mpr
      ⟨(mem_erase.mp (h.sub _ (mem_union_left _ hi))).1,h₁.sub _ hi⟩,h₁.left,h₁.right⟩,h₂⟩
  rintro ⟨h,h'⟩
  have hc := r.restore s hp (h.enlarge (erase_subset _ _)) h'
  refine ⟨hc.copy,?_,h'.2,h'.2⟩
  intro i hi
  refine mem_erase.mpr ⟨?_,hc.sub _ hi⟩
  rcases mem_union.mp hi with hi|hi
  · exact (mem_erase.mp (h.sub _ hi)).1
  exact fun he => s.div.not_left (he ▸ h'.1.2.1 _ hi)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

/-- Use the two-terminal measurements only when the first terminal
keeps at least two neighbors. -/
private structure HighPoll (G : SimpleGraph V) (U : Finset V) (a b : V) (H : SimpleGraph V)
    (T : Finset V) (c d : V) : Prop where
  size : U.card = T.card
  left : OnePoll G (U.erase b) a H (T.erase d) c
  right : OnePoll G (U.erase a) b H (T.erase c) d
  forward : ∀ P ⊂ U, SafePair G P a b → Linked G P → 2 ≤ (nbr G P a).card →
    tally (Passage G P G U a b a b) = tally (Passage G P H T a b c d)
  backward : ∀ Q ⊂ T, SafePair H Q c d → Linked H Q → 2 ≤ (nbr H Q c).card →
    tally (Passage H Q H T c d c d) = tally (Passage H Q G U c d a b)

private lemma HighPoll.symm (h : HighPoll G U a b H T c d)
    (r : Network G U a b) (s : Network H T c d) : HighPoll H T c d G U a b :=
  ⟨h.size.symm,h.left.symm (by rw [card_erase_of_mem r.finish,card_erase_of_mem s.finish,h.size]),
    h.right.symm (by rw [card_erase_of_mem r.start,card_erase_of_mem s.start,h.size]),
    h.backward,h.forward⟩

private structure Prefix (G : SimpleGraph V) (U L R : Finset V) (a b z : V)
    (H : SimpleGraph V) (T X Y : Finset V) (c d w : V) : Prop where
  src : HeadBlock G U L R a b z
  dst : HeadBlock H T X Y c d w
  data : HighPoll G U a b H T c d
  iso : OrderedIso G (insert z L) a z H (insert w X) c w

private lemma Prefix.symm (h : Prefix G U L R a b z H T X Y c d w) :
    Prefix H T X Y c d w G U L R a b z :=
  ⟨h.dst,h.src,h.data.symm h.src.net h.dst.net,h.iso.symm⟩

private lemma Prefix.size (h : Prefix G U L R a b z H T X Y c d w) : L.card = X.card :=
  le_antisymm (h.src.size h.dst h.data.left) (h.dst.size h.src h.symm.data.left)

omit [Fintype V] in
private lemma HeadBlock.total (r : HeadBlock G U L R a b z) : (insert z R).card + L.card = U.card :=
  (card_union_of_disjoint r.clear.symm).symm.trans (congrArg Finset.card r.div.whole)

private lemma Prefix.equal (h : Prefix G U L R a b z H T X Y c d w) :
    (insert z R).card = (insert w Y).card := by
  have ht := h.src.total
  rw [h.size,h.data.size] at ht
  exact Nat.add_right_cancel (ht.trans h.dst.total.symm)

private lemma Prefix.pass (h : Prefix G U L R a b z H T X Y c d w)
    (hp : P ⊂ insert z R) (ht : SafePair G P z b) (hl : Linked G P) :
    tally (Passage G P G (insert z R) z b z b) =
      tally (Passage G P H (insert w Y) z b w d) := by
  have r := h.src
  have s := h.dst
  have he : insert z L ⊆ P ∪ L := insert_subset (mem_union_left _ ht.1) subset_union_right
  have hv := h.data.forward _ (r.strict hp) (r.step_pair hp.1 hl ht)
    (r.together ht.1 hl) (r.deg.trans (card_le_card (nbr_le _ _ he)))
  rw [r.both r rfl hp.1 hl ht.1 ht.2.1,r.both s h.size hp.1 hl ht.1 ht.2.1] at hv
  exact (pass_uses G G _ ht.1 ht.2.1 z b).isolate
    ((edge_uses _ _ _ _ _ _).mark r.div.start a) (pass_uses G H _ ht.1 ht.2.1 w d)
    ((edge_uses _ _ _ _ _ _).mark r.div.start c) (r.clear.mono_right hp.1) r.clear s.clear
    (h.iso.weighted r.div.away s.div.away)
    (e := Equiv.refl _) ⟨EdgePart.ident _ _ _,rfl⟩ hv

private lemma Prefix.both (h : Prefix G U L R a b z H T X Y c d w) :
    BothPoll G (insert z R) z b H (insert w Y) w d := by
  intro K S i j _ hs ht hl
  have hs' := lt_of_lt_of_eq hs h.equal
  exact count_both ht hl (fun _ hp he => h.pass
    ⟨hp,fun hh => hs.not_ge ((card_le_card hh).trans he.le)⟩)
    (fun _ hp he => h.symm.pass ⟨hp,fun hh => hs'.not_ge ((card_le_card hh).trans he.le)⟩)

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Prefix.one_at (h : Prefix G U L R a b z H T X Y c d w)
    (hp : P ⊆ (insert z R).erase b) (ht : SafePair G P z z) (hl : Linked G P)
    (hn : 1 < P.card) :
    tally (Passage G P G ((insert z R).erase b) z z z z) =
      tally (Passage G P H ((insert w Y).erase d) z z w w) := by
  have r := h.src
  have s := h.dst
  have hp' := hp.trans (erase_subset _ _)
  have hz : insert z L ⊆ P ∪ L := insert_subset (mem_union_left _ ht.1) subset_union_right
  have h₁ : P ∪ L ⊆ U.erase b := by
    apply union_subset
    · intro i hi
      exact mem_erase.mpr ⟨(mem_erase.mp (hp hi)).1,r.div.rev.side (hp' hi)⟩
    exact (subset_insert _ _).trans r.core
  have h₂ : SafePair G (P ∪ L) a a := by
    refine ⟨hz r.beginning.start,hz r.beginning.start,?_⟩
    intro i hi _ _
    by_cases h : i ∈ insert z L
    · exact (r.thick _ h).trans (card_le_card (nbr_le _ _ hz))
    have h₀ := not_or.mp (mt mem_insert.mpr h)
    exact (ht.2.2 _ ((mem_union.mp hi).resolve_right h₀.2) h₀.1 h₀.1).trans
      (card_le_card (nbr_le _ _ subset_union_left))
  have hv := h.data.left G _ a (hn.trans_le (card_le_card subset_union_left))
    (card_le_card h₁) h₂ (r.together ht.1 hl)
  rw [r.one r rfl hp' hl ht.1 hn,r.one s h.size hp' hl ht.1 hn] at hv
  exact (pass_uses G G _ ht.1 ht.1 z z).isolate
    ((edge_uses _ _ _ _ _ _).mark r.div.start a) (pass_uses G H _ ht.1 ht.1 w w)
    ((edge_uses _ _ _ _ _ _).mark r.div.start c) (r.clear.mono_right hp')
    (r.clear.mono_right (erase_subset _ _)) (s.clear.mono_right (erase_subset _ _))
    (h.iso.weighted r.div.away s.div.away)
    (e := Equiv.refl _) ⟨EdgePart.ident _ _ _,rfl⟩ hv

private lemma Prefix.one (h : Prefix G U L R a b z H T X Y c d w) :
    OnePoll G ((insert z R).erase b) z H ((insert w Y).erase d) w := by
  intro K S i hn _ ht hl
  exact count_both ht hl (fun _ hp he ht' hl' => h.one_at hp ht' hl' (he.symm ▸ hn))
    (fun _ hp he ht' hl' => h.symm.one_at hp ht' hl' (he.symm ▸ hn))

private lemma Prefix.edge_preserved (h : Prefix G U L R a b z H T X Y c d w) (he : G.Adj z b) :
    H.Adj w d := by
  have r := h.src
  have s := h.dst
  by_cases hn : 2 < (insert z R).card
  · have hsub := insert_subset r.rest.start (singleton_subset_iff.mpr r.rest.finish)
    have hs : ({z,b} : Finset V) ⊂ insert z R := by
      refine ⟨hsub,fun hh => hn.not_ge ?_⟩
      simpa [card_pair r.rest.ne] using card_le_card hh
    have ht : SafePair G {z,b} z b := by
      refine ⟨mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _),?_⟩
      intro i hi hv hb
      exact (hb (mem_singleton.mp ((mem_insert.mp hi).resolve_left hv))).elim
    obtain ⟨f,hf⟩ := h.both.open_test r.rest.ne hs ht (linked_pair he)
    rw [← hf.left,← hf.right]
    exact (hf.copy _ ht.1 _ ht.2.1).mp he
  obtain ⟨i,hi,j,hj,hj',he⟩ := (s.div.rev.link s.link).out
    (singleton_subset_iff.mpr s.rest.start) (mem_singleton_self _) s.rest.finish
    (fun h => s.rest.ne (mem_singleton.mp h).symm)
  have hsize := h.equal
  have hv : insert w Y = {w,d} :=
    (eq_of_subset_of_card_le (insert_subset s.rest.start (singleton_subset_iff.mpr s.rest.finish))
      (by rw [card_pair s.rest.ne]; omega)).symm
  rw [hv,mem_insert] at hj
  rw [mem_singleton.mp hi,mem_singleton.mp (hj.resolve_left (by simpa using hj'))] at he
  exact he

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

/-- Split the probe at the preimage of the cut vertex whenever it occurs. -/
private def traceAt (S L : Finset V) (z : V) (f : V ≃ V) : Option (V × Finset V) :=
  if f.symm z ∈ S then some (f.symm z, S.filter fun i => f i ∈ L) else none

private structure Slice (K : SimpleGraph V) (S : Finset V) (i j : V) (P : Finset V) : Prop where
  inside : Piece K P (S.erase j)
  start : i ∈ S \ P
  cut : j ∈ S \ P
  ne : j ≠ i

private lemma Slice.off (h : Slice K S i j P) (hu : u ∈ P) (hv : v ∈ S \ P) (hv' : v ≠ j) :
    ¬ K.Adj u v :=
  fun he => (mem_sdiff.mp hv).2 (h.inside.2 _ hu _
    (mem_erase.mpr ⟨hv',(mem_sdiff.mp hv).1⟩) he)

private lemma Slice.safe (h : Slice K S i j P) (ht : SafePair K S i i) :
    SafePair K (S \ P) j i := by
  refine ⟨h.cut,h.start,?_⟩
  intro v hv hj hi
  refine (ht.2.2 _ (mem_sdiff.mp hv).1 hi hi).trans (card_le_card ?_)
  intro u hu
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun h' => h.off h' hv hj he.symm⟩,he⟩

private lemma Slice.link (h : Slice K S i j P) (hl : Linked K S) : Linked K (S \ P) :=
  hl.remainder (mem_sdiff.mp h.cut).1 h.inside

private lemma HeadBlock.blank (r : HeadBlock G U L R a b z) (hi : i ∈ S) (hl : Linked K S) :
    (fun f => Passage K S G (U.erase a) i i b b f ∧ traceAt S L z f = none) =
      Passage K S G ((insert z R).erase z) i i b b := by
  funext f
  apply propext
  constructor
  · rintro ⟨h,he⟩
    have hn : f.symm z ∉ S := by
      intro hh
      simp [traceAt,hh] at he
    have hs := h.out (Finset.Subset.refl _) hn (f.apply_symm_apply z)
    have hs' : S.image f ⊆ U.erase z := by
      intro v hv
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      exact mem_erase.mpr ⟨(mem_erase.mp (hs _ hk)).1,(mem_erase.mp (h.sub _ hk)).2⟩
    have h₁ := (h.along (Finset.Subset.refl _) hl).within r.div.right hs'
      (h.left ▸ mem_image_of_mem f hi) r.div.finish
    rw [erase_insert r.div.rev.away]
    exact ⟨h.copy,fun _ hv => h₁ (mem_image_of_mem _ hv),h.left,h.right⟩
  intro h
  have hn : f.symm z ∉ S := fun hh => (mem_erase.mp (h.sub _ hh)).1 (f.apply_symm_apply _)
  refine ⟨h.enlarge ?_,by simp [traceAt,hn]⟩
  intro k hk
  have hh := (mem_erase.mp hk).2
  exact mem_erase.mpr ⟨fun e => disjoint_right.mp r.clear hh (e.symm ▸ r.div.start),
    r.div.rev.side hh⟩

private lemma HeadBlock.slice (r : HeadBlock G U L R a b z) (hi : i ∈ S)
    (h : Passage K S G (U.erase a) i i b b f)
    (he : traceAt S L z f = some (j,P)) :
    Slice K S i j P ∧ Passage K (S \ P) G (insert z R) j i z b f ∧
      EdgePart K P j G (L.erase a) z f := by
  unfold traceAt at he
  split at he
  swap
  · contradiction
  rename_i hj
  obtain ⟨hj',hP⟩ := Prod.mk.inj (Option.some.inj he)
  subst j P
  let P := S.filter fun k => f k ∈ L
  have hp : Piece K P (S.erase (f.symm z)) := by
    constructor
    · intro v hv
      obtain ⟨hv,hl⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun hh => r.div.away (f.eq_symm_apply.mp hh ▸ hl),hv⟩
    intro v hv k hk he
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hk',hk⟩ := mem_erase.mp hk
    exact mem_filter.mpr ⟨hk,r.div.left.2 _ hv' _ (mem_erase.mpr
      ⟨fun e => hk' (f.eq_symm_apply.mpr e),(mem_erase.mp (h.sub _ hk)).2⟩)
      ((h.copy _ hv _ hk).mp he)⟩
  have h₁ : f.symm z ∉ P := fun hv => (mem_erase.mp (hp.1 hv)).1 rfl
  have hv : i ∉ P := fun h' => r.div.not_left (h.left ▸ (mem_filter.mp h').2)
  have hh : f.symm z ≠ i := fun e =>
    r.div.rev.at_left.2 (h.left.symm.trans (f.symm_apply_eq.mp e).symm)
  refine ⟨⟨hp,mem_sdiff.mpr ⟨hi,hv⟩,mem_sdiff.mpr ⟨hj,h₁⟩,hh⟩,
    ⟨(h.part sdiff_subset).copy,?_,f.apply_symm_apply _,h.left⟩,
    ⟨(h.part (hp.1.trans (erase_subset _ _))).copy,?_,?_⟩⟩
  · intro k hk
    obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
    rw [← r.div.rev.cover_left]
    exact mem_sdiff.mpr ⟨(mem_erase.mp (h.sub _ hk)).2,
      fun h₀ => hk' (mem_filter.mpr ⟨hk,h₀⟩)⟩
  · intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨(mem_erase.mp (h.sub _ hk)).1,hk'⟩
  intro k hk
  rw [h.copy _ (mem_filter.mp hk).1 _ hj,f.apply_symm_apply]

private lemma HeadBlock.slices (r : HeadBlock G U L R a b z) (hi : i ∈ S) (hs : Slice K S i j P) :
    (fun f => Passage K S G (U.erase a) i i b b f ∧ traceAt S L z f = some (j,P)) =
    fun f => Passage K (S \ P) G (insert z R) j i z b f ∧ EdgePart K P j G (L.erase a) z f := by
  funext f
  apply propext
  refine ⟨fun h => (r.slice hi h.1 h.2).2,?_⟩
  rintro ⟨h,h'⟩
  have hp : P ⊆ S := hs.inside.1.trans (erase_subset _ _)
  have he := h'.union h.copy h.sub h.left (fun _ hu _ hv => hs.off hu hv)
    (fun _ hu _ hv => r.div.nocross (mem_erase.mp hu).2 hv)
  rw [sdiff_union_of_subset hp] at he
  have h₁ (v) (hv : v ∈ S) : f v ∈ L ↔ v ∈ P :=
    ⟨fun h₀ => Classical.byContradiction fun hv' =>
      disjoint_left.mp r.clear h₀ (h.sub _ (mem_sdiff.mpr ⟨hv,hv'⟩)),
      fun h₀ => (mem_erase.mp (h'.2.1 _ h₀)).2⟩
  refine ⟨⟨he,?_,h.right,h.right⟩,?_⟩
  · intro v hv
    by_cases hv' : v ∈ P
    · have hh := mem_erase.mp (h'.2.1 _ hv')
      exact mem_erase.mpr ⟨hh.1,r.div.in_left hh.2⟩
    have hh := h.sub _ (mem_sdiff.mpr ⟨hv,hv'⟩)
    exact mem_erase.mpr ⟨fun e => disjoint_right.mp r.clear hh (e.symm ▸ r.div.start),
      r.div.rev.side hh⟩
  have hh : (S.filter fun k => f k ∈ L) = P := by
    ext k
    exact mem_filter.trans ⟨fun h => (h₁ _ h.1).mp h.2,fun h => ⟨hp h,(h₁ _ (hp h)).mpr h⟩⟩
  rw [traceAt,show f.symm z = j from f.symm_apply_eq.mpr h.left.symm,
    if_pos (mem_sdiff.mp hs.cut).1,hh]

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Prefix.slices (h : Prefix G U L R a b z H T X Y c d w)
    (hs : S.card < (insert z R).card) (ht : SafePair K S i i) (hl : Linked K S)
    (j : V) (P : Finset V) :
    tally (fun f => Passage K S G (U.erase a) i i b b f ∧ traceAt S L z f = some (j,P)) =
    tally (fun f => Passage K S H (T.erase c) i i d d f ∧ traceAt S X w f = some (j,P)) := by
  have r := h.src
  have s := h.dst
  by_cases hv : Slice K S i j P
  swap
  · have h₀ (G : SimpleGraph V) (U L R : Finset V) (a b z : V) (r : HeadBlock G U L R a b z) :
        tally (fun f => Passage K S G (U.erase a) i i b b f ∧
          traceAt S L z f = some (j,P)) = 0 :=
      sum_eq_zero fun _ _ => if_neg fun hh => hv (r.slice ht.1 hh.1 hh.2).1
    rw [h₀ _ _ _ _ _ _ _ r,h₀ _ _ _ _ _ _ _ s]
  rw [r.slices ht.1 hv,s.slices ht.1 hv]
  have h₁ := hv.safe ht
  have h₂ := h.both _ _ _ _ hv.ne (lt_of_le_of_lt (card_le_card sdiff_subset) hs) h₁ (hv.link hl)
  have h₃ := h.iso.without r.div.away s.div.away r.div.at_left.2 s.div.at_left.2 K P j
  exact (pass_uses K G _ h₁.1 h₁.2.1 z b).dual (edge_uses _ _ _ _ _ _)
    (pass_uses K H _ h₁.1 h₁.2.1 w d) (edge_uses _ _ _ _ _ _) Finset.disjoint_sdiff
    (r.clear.mono_left (erase_subset _ _)) (s.clear.mono_left (erase_subset _ _)) h₃ h₂

private lemma Prefix.other (h : Prefix G U L R a b z H T X Y c d w) :
    OnePoll G ((insert z R).erase z) b H ((insert w Y).erase w) d := by
  intro K S i hn hs ht hl
  have r := h.src
  have s := h.dst
  have h₀ := hs.trans_lt (card_erase_lt_of_mem (mem_insert_self _ _))
  have hsub : (insert z R).erase z ⊆ U.erase a := by
    intro v hv
    have h := (mem_erase.mp hv).2
    exact mem_erase.mpr ⟨fun e => disjoint_right.mp r.clear h (e.symm ▸ r.div.start),r.div.rev.side h⟩
  have hh := h.data.right K S i hn (hs.trans (card_le_card hsub)) ht hl
  rw [← tally_fiber _ (traceAt S L z),← tally_fiber (Passage K S H (T.erase c) i i d d)
    (traceAt S X w),Fintype.sum_option,Fintype.sum_option,r.blank ht.1 hl,s.blank ht.1 hl] at hh
  have he : ∑ t : V × Finset V, tally (fun f => Passage K S G (U.erase a) i i b b f ∧
      traceAt S L z f = some t) =
      ∑ t : V × Finset V, tally (fun f => Passage K S H (T.erase c) i i d d f ∧
      traceAt S X w f = some t) := by
    apply sum_congr rfl
    rintro ⟨j,P⟩ _
    exact h.slices h₀ ht hl j P
  rw [he] at hh
  omega

private lemma Prefix.poll (h : Prefix G U L R a b z H T X Y c d w) :
    Poll G (insert z R) z b H (insert w Y) w d :=
  ⟨h.equal,⟨h.edge_preserved,h.symm.edge_preserved⟩,h.both,h.one,h.other⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Divide.crossing (h : Divide G U L R a b z) (k : Divide H T X Y c d w)
    (ho : OrderedIso G (insert z L) a z H (insert w X) c w) :
    ∃ f, Passage G (insert z L) H T a b c d f ∧ f z = w := by
  obtain ⟨f,hf,ha,hz⟩ := ho
  have h₁ := pass_uses G H (insert w X) (mem_insert_of_mem h.start) (mem_insert_self z L) c w
  have hm : Passage G (insert z L) H (insert w X) a z c w f :=
    ⟨hf.adj,fun _ hi => (hf.mem _).mp hi,ha,hz⟩
  obtain ⟨g,hg,hd⟩ := h₁.put (disjoint_right.mp h.exclusive h.finish)
    (disjoint_right.mp k.exclusive k.finish) ⟨_,hm⟩
  exact ⟨g,⟨hg.copy,(hg.enlarge k.side).sub,hg.left,hd⟩,hg.right⟩

private lemma HeadBlock.glue (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (he : U.card = T.card)
    (hl : OrderedIso G (insert z L) a z H (insert w X) c w)
    (hr : OrderedIso G (insert z R) z b H (insert w Y) w d) :
    OrderedIso G U a b H T c d := by
  obtain ⟨f,hf,hz⟩ := r.div.crossing s.div hl
  obtain ⟨g,hg,hw⟩ := r.div.rev.crossing s.div.rev hr.rev
  exact r.div.weld (f := f) (g := g) r.cut.conn (r.div.rev.start_side r.net.rev.run_clean) s.div he
    (mem_singleton_self z) (by rw [singleton_union]; exact hf)
    (by rw [singleton_union]; exact hg.rev) hz hw

private lemma Prefix.finish (h : Prefix G U L R a b z H T X Y c d w)
    (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H) : OrderedIso G U a b H T c d :=
  h.src.glue h.dst h.data.size h.iso (h.poll.recover h.src.rest h.dst.rest hm hm')

private lemma HighPoll.extend (h : HighPoll G U a b H T c d)
    (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hp : P ⊂ insert z R) (ht : SafePair G P z b) (hl : Linked G P) :
    Prefix G U L R a b z H T X Y c d w := by
  have hs : insert z L ⊆ P ∪ L := insert_subset (mem_union_left _ ht.1) subset_union_right
  have hw := r.strict hp
  have hv := pass_positive (Passage.ident G a b hw.1)
  rw [h.forward _ hw (r.step_pair hp.1 hl ht) (r.together ht.1 hl)
    (r.deg.trans (card_le_card (nbr_le _ _ hs)))] at hv
  obtain ⟨f,hf⟩ := count_pos hv
  have hsize := le_antisymm (r.size s h.left) (s.size r (h.symm r.net s.net).left)
  obtain ⟨i,hi,hi',he⟩ := r.tip hp.1 hl ht.1 (one_lt_card.mpr ⟨_,ht.1,_,ht.2.1,r.rest.ne⟩)
  obtain ⟨hm,hz⟩ := r.forced s hsize hs hf.copy hf.sub hf.left (mem_union_left _ hi) hi' he
  exact ⟨r,s,h,f,hm,hf.left,hz⟩

private lemma HighPoll.path (h : HighPoll G U a b H T c d)
    (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (hn : ¬ OrderedIso G U a b H T c d) : MinimalLink G (insert z R) z b := by
  obtain ⟨P,p⟩ := choose_route (r.div.rev.link r.link) r.rest.start r.rest.finish
  by_cases he : insert z R ⊆ P
  · exact (Finset.Subset.antisymm p.sub he) ▸ p.path
  exact (hn ((h.extend r s ⟨p.sub,he⟩ p.safe p.path.1).finish hm hm')).elim

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

private lemma noChord.excluded (hm : ¬ HasK4Minor G) (a b : V) : ¬ HasK4Minor (noChord G a b) := by
  rintro ⟨B,h₁,h₂,h₃,h₄⟩
  apply hm
  refine ⟨B,h₁,h₂,fun i => (h₃ i).mono ?_,?_⟩
  · exact fun _ _ he => he.1
  intro i j h
  obtain ⟨u,hu,v,hv,he⟩ := h₄ i j h
  exact ⟨_,hu,_,hv,he.1⟩

private lemma noChord.outside (G : SimpleGraph V) (U : Finset V) (a b : V) :
    nbr (noChord G a b) U a = nbr G (innerPair U a b) a ∧
    nbr (noChord G a b) U b = nbr G (innerPair U a b) b := by
  constructor <;> ext i <;> rw [nbr,nbr,mem_filter,mem_filter,inner_iff] <;>
    simp only [noChord,ne_eq,not_true_eq_false,false_and,and_false,false_or] <;> tauto

private lemma noChord.agree (G : SimpleGraph V) (a b : V) (hi : i ≠ b) (hj : j ≠ b) :
    G.Adj i j ↔ (noChord G a b).Adj i j := by
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  by_cases h₁ : i = a
  · exact .inr ⟨fun he => h.ne (h₁.trans he.symm),hj⟩
  exact .inl ⟨h₁,hi⟩

private lemma noChord.swap (G : SimpleGraph V) (a b : V) : noChord G a b = noChord G b a := by
  ext
  simp only [noChord]
  tauto

private lemma noChord.avoids (K G : SimpleGraph V) (S T : Finset V) (i a b : V) :
    Passage K S G (T.erase b) i i a a = Passage K S (noChord G a b) (T.erase b) i i a a := by
  funext f
  apply propext
  constructor
  · intro h
    exact ⟨fun _ hi _ hj => (h.copy _ hi _ hj).trans (noChord.agree _ _
      _ (mem_erase.mp (h.sub _ hi)).1 (mem_erase.mp (h.sub _ hj)).1),h.sub,h.left,h.right⟩
  intro h
  exact ⟨fun _ hi _ hj => (h.copy _ hi _ hj).trans (noChord.agree _ _
    _ (mem_erase.mp (h.sub _ hi)).1 (mem_erase.mp (h.sub _ hj)).1).symm,h.sub,h.left,h.right⟩

private lemma Stand.bare [Fintype V] (r : Stand G U u x a b) (hc : Robust G u) :
    Network (noChord G a b) U a b := by
  have ht := (r.network hc).run
  have ho (i) (hi : i ∈ shell G x) : i ∉ innerPair U a b :=
    fun h => mem_compl.mp (r.inner ▸ h) hi
  have h₀ : x ≠ a ∧ x ≠ b := ⟨r.toPairRoot.edge.ne,r.toPairRoot.rev.edge.ne⟩
  refine ⟨r.pin,r.rev.pin,⟨r.ne,ht.left,ht.right,?_⟩,?_⟩
  · intro S hs hn z hz hz'
    obtain ⟨i,hi,j,hj,hj',hj'',he⟩ := ht.out _ hs hn _ hz hz'
    exact ⟨i,hi,j,hj,hj',hj'',he,.inl (inner_iff.mp (hs hi)).2⟩
  exact ⟨{a,x},linked_pair ⟨r.toPairRoot.edge.symm,.inr h₀⟩,mem_insert_self _ _,
    by simp [r.ne.symm,h₀.2.symm],
    disjoint_insert_left.mpr ⟨ht.left,disjoint_singleton_left.mpr (ho _ (shell_center _ _))⟩,
    x,mem_insert_of_mem (mem_singleton_self _),r.toPairRoot.rev.edge,.inl h₀⟩

private lemma Network.frontier (r : Network G U a b) (hm : ¬ HasK4Minor G)
    (hl : Linked G (innerPair U a b)) (ha : 2 ≤ (nbr G U a).card) (he : ¬ G.Adj a b) :
    ∃ L R z, HeadBlock G U L R a b z := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nbr G U a).card by omega)
  obtain ⟨hi,he'⟩ := mem_filter.mp hi
  have hn : (innerPair U a b).Nonempty :=
    ⟨i,inner_iff.mpr ⟨hi,he'.ne',fun h => he (h ▸ he')⟩⟩
  have hc := (r.run.test hn hl).1
  have hu := hc.link
  rw [fullPair.mk r.start r.finish] at hu
  obtain ⟨z,hz,hz'⟩ := outside_barrier hm r.run.right r.ext hc
  have hk : SameInside G G a b := fun _ _ _ _ => Iff.rfl
  obtain ⟨hz,h₁,h₂⟩ := inner_iff.mp hz
  obtain ⟨L,R,k⟩ := (hk.separate he r.ne hz').split hz r.start r.finish h₁.symm h₂.symm
  obtain ⟨L,R,z,h⟩ := first_exists k r.run_clean hu
  exact ⟨_,_,_,h,r,hu,ha⟩

private lemma Stand.start_block [Fintype V] (r : Stand G U u x a b) (hc : Robust G u) (hm : ¬ HasK4Minor G)
    (hl : Linked G (shell G x)ᶜ) (ha : 2 ≤ (nbr G (shell G x)ᶜ a).card) :
    ∃ L R z, HeadBlock (noChord G a b) U L R a b z := by
  apply (r.bare hc).frontier (noChord.excluded hm a b) _ _ (noChord.missing _ _ _)
  · exact (noChord.inside G a b).symm.link (by rwa [r.inner])
  rw [(noChord.outside G U a b).1,r.inner]
  exact ha

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma OnePoll.bare (h : OnePoll G (U.erase b) a H (T.erase d) c) :
    OnePoll (noChord G a b) (U.erase b) a (noChord H c d) (T.erase d) c := by
  intro K S i hn hs ht hl
  rw [← noChord.avoids,← noChord.avoids]
  exact h _ _ _ hn hs ht hl

private lemma OnePoll.other (h : OnePoll G (U.erase a) b H (T.erase c) d) :
    OnePoll (noChord G a b) (U.erase a) b (noChord H c d) (T.erase c) d := by
  rw [noChord.swap,noChord.swap H]
  exact h.bare

private lemma no_low_match (hb : (nbr H T d).card ≤ 1) (hp : a ∈ P) (ha : 2 ≤ (nbr G P a).card)
    (b c : V) : tally (Passage G P H T a b d c) = 0 := by
  refine sum_eq_zero fun f _ => if_neg fun h => ?_
  have hv := h.copy.image.degree hp
  rw [h.left] at hv
  have hh := card_le_card (nbr_le H d (h.into (Finset.Subset.refl _)))
  omega

private lemma Survey.high_only (h : Survey G U a b H T c d)
    (hb : (nbr G U b).card ≤ 1) (hd : (nbr H T d).card ≤ 1)
    (hp : P ⊂ U) (ht : SafePair G P a b) (hl : Linked G P) (ha : 2 ≤ (nbr G P a).card) :
    tally (Passage G P G U a b a b) = tally (Passage G P H T a b c d) := by
  have hh := h _ hp ht hl
  unfold pairSum at hh
  rwa [no_low_match hb ht.1 ha,no_low_match hd ht.1 ha,add_zero,add_zero] at hh

private lemma Aligned.high_poll (h : Aligned G H σ U u x) (r : Stand G U u x a b)
    (s : Stand H U u x c d) (he : G.Adj a b ↔ H.Adj c d)
    (hl : Linked G (shell G x)ᶜ) (hl' : Linked H (shell H x)ᶜ)
    (ha : 2 ≤ (nbr G (shell G x)ᶜ a).card) (hb : (nbr G (shell G x)ᶜ b).card ≤ 1)
    (hc : 2 ≤ (nbr H (shell H x)ᶜ c).card) (hd : (nbr H (shell H x)ᶜ d).card ≤ 1) :
    HighPoll (noChord G a b) U a b (noChord H c d) U c d := by
  obtain ⟨hp,hq⟩ := h.one_set r s hl hl' ha hb hc hd
  have hk := noChord.inside G a b
  have hj := noChord.inside H c d
  have hh := iff_of_false (noChord.missing G a b) (noChord.missing H c d)
  have h₁ := h.survey r.toPairRoot s.toPairRoot hk hj (fun _ _ he => he.1) hh he
  have h₂ := h.flip.survey s.toPairRoot r.toPairRoot hj hk (fun _ _ he => he.1) hh.symm he.symm
  rw [← r.inner,← (noChord.outside G U a b).2] at hb
  rw [← s.inner,← (noChord.outside H U c d).2] at hd
  exact ⟨rfl,hp.bare,hq.other,fun _ => h₁.high_only hb hd,fun _ => h₂.high_only hd hb⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private def NearTests (G : SimpleGraph V) (U : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) :=
  ∀ P ⊂ U, SafePair G P a b → Linked G P →
    P.card + 1 < U.card ∨ 2 ≤ (nbr G P a).card →
    tally (Passage G P G U a b a b) = tally (Passage G P H T a b c d)

private structure NearPoll (G : SimpleGraph V) (U : Finset V) (a b : V)
    (H : SimpleGraph V) (T : Finset V) (c d : V) : Prop where
  size : U.card = T.card
  chord : G.Adj a b ↔ H.Adj c d
  right : OnePoll G (U.erase a) b H (T.erase c) d
  tests : NearTests G U a b H T c d
  back : NearTests H T c d G U a b

private lemma NearPoll.symm (h : NearPoll G U a b H T c d) (ha : a ∈ U) (hc : c ∈ T) :
    NearPoll H T c d G U a b := ⟨h.size.symm,h.chord.symm,
      h.right.symm (by rw [card_erase_of_mem ha,card_erase_of_mem hc,h.size]),h.back,h.tests⟩

omit [Fintype V] in
private lemma passage_rev (G H : SimpleGraph V) (S T : Finset V) (a b c d : V) :
    Passage G S H T a b c d = Passage G S H T b a d c := by
  funext f
  exact propext ⟨Passage.rev,Passage.rev⟩

private lemma NearTests.peel (h : NearTests G U a b H T c d) (he : G.Adj a b ↔ H.Adj c d)
    (r : Exit G U b a v) (s : Exit H T d c w) :
    NearTests G (U.erase b) a v H (T.erase d) c w := by
  intro P hp ht hl hn
  have hb : b ∉ P := fun hh => (mem_erase.mp (hp.1 hh)).1 rfl
  have hs : insert b P ⊂ U := by
    refine ⟨insert_subset r.net.start (hp.1.trans (erase_subset _ _)),fun h => hp.2 fun i hi => ?_⟩
    exact (mem_insert.mp (h (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  have h₁ : (insert b P).card + 1 < U.card ∨ 2 ≤ (nbr G (insert b P) a).card := by
    rcases hn with hn|hn
    · left
      rw [card_insert_of_notMem hb,← card_erase_add_one r.net.start]
      exact Nat.add_lt_add_right hn _
    exact .inr (hn.trans (card_le_card (nbr_le _ _ (subset_insert _ _))))
  have hh := h _ hs (r.wider hp.1 ht.rev hl).rev (hl.insert_vertex ht.2.1 r.sole.edge) h₁
  have he' : G.Adj b a ↔ H.Adj d c := by rw [G.adj_comm,H.adj_comm,he]
  rw [passage_rev G G,passage_rev G H] at hh ⊢
  rw [r.ratio r Iff.rfl hp.1 ht.2.1 ht.1,r.ratio s he' hp.1 ht.2.1 ht.1,hh]

private lemma OnePoll.trim_arm (h : OnePoll G (U.erase b) a H (T.erase d) c)
    (r : Exit G U a b v) (s : Exit H T c d w)
    (hp : P ⊆ (U.erase b).erase a) (hn : 1 < P.card)
    (ht : SafePair G P v v) (hl : Linked G P) :
    tally (Passage G P G ((U.erase b).erase a) v v v v) =
      tally (Passage G P H ((T.erase d).erase c) v v w w) := by
  have ha : a ∉ P := fun h => (mem_erase.mp (hp h)).1 rfl
  have hs := insert_subset r.in_one (hp.trans (erase_subset _ _))
  rw [r.one_ratio r hp ht.1,r.one_ratio s hp ht.1,
    h _ _ a (hn.trans_le (card_le_card (subset_insert _ _))) (card_le_card hs)
      (ht.more hn hl ha r.sole.edge) (hl.insert_vertex ht.1 r.sole.edge)]

private lemma NearTests.chord (h : NearTests G U a b H T c d) (r : Network G U a b) (s : Network H T c d)
    (he : U.card = T.card) (hc : 2 ≤ (nbr H T c).card) (ha : G.Adj a b) : H.Adj c d := by
  by_cases h₁ : 3 < U.card
  swap
  · by_contra hn
    have hs : nbr H T c ⊆ (T.erase c).erase d := by
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun hh => hn (hh ▸ he),mem_erase.mpr ⟨he.ne',hi⟩⟩
    have hh := hc.trans (card_le_card hs)
    have ht := s.inner_card
    unfold innerPair at ht
    omega
  have hsub := insert_subset r.start (singleton_subset_iff.mpr r.finish)
  have hp : ({a,b} : Finset V) ⊂ U := ⟨hsub,fun he =>
    h₁.not_ge ((card_le_card he).trans (by rw [card_pair r.ne]; decide))⟩
  have ht : SafePair G {a,b} a b := by
    refine ⟨mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _),?_⟩
    intro i hi hv hb
    exact (hb (mem_singleton.mp ((mem_insert.mp hi).resolve_left hv))).elim
  have hh := pass_positive (Passage.ident G a b hsub)
  rw [h _ hp ht (linked_pair ha) (.inl (by rw [card_pair r.ne]; exact h₁))] at hh
  obtain ⟨f,hf⟩ := count_pos hh
  rw [← hf.left,← hf.right]
  exact (hf.copy _ ht.1 _ ht.2.1).mp ha

private lemma NearPoll.trim (h : NearPoll G U a b H T c d) (r : Exit G U b a v) (s : Exit H T d c w)
    (ha : 2 ≤ (nbr G (U.erase b) a).card) (hc : 2 ≤ (nbr H (T.erase d) c).card) :
    NearPoll G (U.erase b) a v H (T.erase d) c w := by
  have h₁ := h.tests.peel h.chord r s
  have h₂ := h.back.peel h.chord.symm s r
  have he : (U.erase b).card = (T.erase d).card := by
    rw [card_erase_of_mem r.net.start,card_erase_of_mem s.net.start,h.size]
  refine ⟨he,⟨h₁.chord r.drop.rev s.drop.rev he hc,h₂.chord s.drop.rev r.drop.rev he.symm ha⟩,
    ?_,h₁,h₂⟩
  rw [erase_right_comm,erase_right_comm (s := T)]
  intro K S i hn _ ht hl
  have h' := h.symm r.net.finish s.net.finish
  exact count_both ht hl (fun _ hp he => h.right.trim_arm r s hp (he.symm ▸ hn))
    (fun _ hp he => h'.right.trim_arm s r hp (he.symm ▸ hn))

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

/-- A left block with terminal z followed by a single path out to b. -/
private structure Tipped (G : SimpleGraph V) (U L R : Finset V) (a b z : V) : Prop where
  net : Network G U a b
  head : a ∈ L
  sep : Disjoint L R
  cover : R ∪ L = U
  path : MinimalLink G R b z
  wall : ∀ i ∈ L, ∀ j ∈ R, j ≠ z → ¬ G.Adj i j
  high : 2 ≤ (nbr G (insert z L) a).card

private lemma HeadBlock.tipped (r : HeadBlock G U L R a b z) (h : MinimalLink G (insert z R) z b) :
    Tipped G U L (insert z R) a b z :=
  ⟨r.net,r.div.start,r.clear,r.div.whole,⟨h.1,h.2.2.1,h.2.1,fun _ hs ha hb =>
    h.2.2.2 _ hs hb ha⟩,fun _ hi _ hj => r.div.nocross hi hj,r.deg⟩

private lemma Tipped.last (r : Tipped G U L R a b z) (he : b = z) : U = insert z L := by
  have h₁ : R = {z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr r.path.2.2.1)
    (by rw [card_singleton]; exact (r.path.eq_one.mp he).le)).symm
  rw [← r.cover,h₁,singleton_union]

private lemma Tipped.more (r : Tipped G U L R a b z) (he : b ≠ z) :
    2 ≤ (nbr G (U.erase b) a).card := by
  have hl : insert z L ⊆ U.erase b := by
    rw [← r.cover]
    refine insert_subset (mem_erase.mpr ⟨he.symm,mem_union_left _ r.path.2.2.1⟩) ?_
    exact fun _ hi => mem_erase.mpr ⟨fun e =>
      disjoint_left.mp r.sep hi (e.symm ▸ r.path.2.1),mem_union_right _ hi⟩
  exact r.high.trans (card_le_card (nbr_le _ _ hl))

private lemma Tipped.advance (r : Tipped G U L R a b z) (he : b ≠ z) :
    ∃ v, Exit G U b a v ∧ Tipped G (U.erase b) L (R.erase b) a v z := by
  obtain ⟨v,p,hv⟩ := r.path.tail he
  have hr : R ⊆ U := by rw [← r.cover];exact subset_union_left
  have hl : b ∉ L := disjoint_right.mp r.sep r.path.2.1
  have hx : Exit G U b a v := by
    refine ⟨r.net.rev,inner_iff.mpr ⟨hr (mem_erase.mp p.2.1).2,
      (mem_erase.mp p.2.1).1,fun h => disjoint_right.mp r.sep
        (mem_erase.mp p.2.1).2 (h.symm ▸ r.head)⟩,?_⟩
    intro i hi
    obtain ⟨hi,hb,_⟩ := inner_iff.mp hi
    rw [← r.cover] at hi
    rcases mem_union.mp hi with hi|hi
    · rw [G.adj_comm,hv _ (mem_erase.mpr ⟨hb,hi⟩)]
    exact iff_of_false (r.wall _ hi _ r.path.2.1 he)
      (fun h => disjoint_left.mp r.sep hi (h.symm ▸ (mem_erase.mp p.2.1).2))
  refine ⟨_,hx,hx.drop.rev,r.head,r.sep.mono_right (erase_subset _ _),?_,p,
    fun _ hi _ hj => r.wall _ hi _ (mem_erase.mp hj).2,r.high⟩
  rw [← r.cover]
  ext i
  simp only [mem_union,mem_erase]
  have h₀ (h : i ∈ L) : i ≠ b := fun h₁ => hl (h₁ ▸ h)
  tauto

private lemma Tipped.peel [Fintype V] (r : Tipped G U L R a b z) (s : Tipped H T X Y c d w)
    (h : NearPoll G U a b H T c d) (he : R.card = Y.card) :
    NearPoll G (insert z L) a z H (insert w X) c w := by
  induction R using Finset.strongInductionOn generalizing U T a b c d Y with
  | _ R ih =>
    by_cases hb : b = z
    · have hd := s.path.eq_one.mpr (he.symm.trans (r.path.eq_one.mp hb))
      rw [← r.last hb,← s.last hd,← hb,← hd]
      exact h
    have hd : d ≠ w := fun h => hb (r.path.eq_one.mpr (he.trans (s.path.eq_one.mp h)))
    obtain ⟨v,hv,r'⟩ := r.advance hb
    obtain ⟨k,hk,s'⟩ := s.advance hd
    exact ih _ (erase_ssubset r.path.2.1) r' s' (h.trim hv hk (r.more hb) (s.more hd))
      (by rw [card_erase_of_mem r.path.2.1,card_erase_of_mem s.path.2.1,he])

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

omit [Fintype V] in
private lemma passage_noChord (G H : SimpleGraph V) (P T : Finset V) (he : G.Adj a b ↔ H.Adj c d) :
    Passage (noChord G a b) P (noChord H c d) T a b c d = Passage G P H T a b c d := by
  have hk := noChord.inside G a b
  have hj := noChord.inside H c d
  have hh := iff_of_false (noChord.missing G a b) (noChord.missing H c d)
  funext f
  apply propext
  exact ⟨fun h => ⟨hk.symm.move hj.symm h.left h.right he h.copy,h.sub,h.left,h.right⟩,
    fun h => ⟨hk.move hj h.left h.right hh h.copy,h.sub,h.left,h.right⟩⟩

private lemma Aligned.part_size (h : Aligned G H σ U u x) : U.card + 2 = Fintype.card V := by
  have hu : u ∉ U := fun hh => ((h.part _).mp hh).1 rfl
  have hx : x ∉ insert u U := by
    simp only [mem_insert,not_or]
    exact ⟨h.leaf.ne.symm,fun hh => ((h.part _).mp hh).2 rfl⟩
  have he : insert x (insert u U) = univ := by
    ext i; simp only [mem_insert,mem_univ,h.part]; tauto
  have hs := congrArg Finset.card he
  rw [card_insert_of_notMem hx,card_insert_of_notMem hu,card_univ] at hs
  exact hs

private lemma Aligned.near_test (h : Aligned G H σ U u x) (r : Contrast G H u x a b c d)
    (hp : HighPoll (noChord G a b) U a b (noChord H c d) U c d) :
    NearTests (noChord G a b) U a b (noChord H c d) U c d := by
  intro P hs ht hl hh
  rcases hh with hn|hh
  swap
  · exact hp.forward _ hs ht hl hh
  have h₁ : SafePair G P a b := by
    refine ⟨ht.1,ht.2.1,fun i hi ha hb => (ht.2.2 i hi ha hb).trans (card_le_card ?_)⟩
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩
  have h₂ : Linked G P := fun p i hi h₁ hs =>
    hl p i hi h₁ fun _ hu _ hv he => hs _ hu _ hv he.1
  rw [passage_noChord G G _ _ Iff.rfl,passage_noChord G H _ _ r.edge]
  exact h.sort r hs h₁ h₂ (.inl (by have h₃ := h.part_size; omega))

private lemma Aligned.near (h : Aligned G H σ U u x) (r : Contrast G H u x a b c d)
    (hp : HighPoll (noChord G a b) U a b (noChord H c d) U c d)
    (k : Network (noChord G a b) U a b) (m : Network (noChord H c d) U c d) :
    NearPoll (noChord G a b) U a b (noChord H c d) U c d :=
  ⟨rfl,iff_of_false (noChord.missing _ _ _) (noChord.missing _ _ _),hp.right,
    h.near_test r hp,h.flip.near_test r.rev (hp.symm k m)⟩

private lemma HighPoll.rooted (h : HighPoll G U a b H T c d) (r : HeadBlock G U L R a b z)
    (s : HeadBlock H T X Y c d w) :
    ∃ f, Moves G (insert z L) H (insert w X) f ∧ f a = c := by
  have hn : 1 < (insert z L).card := one_lt_card.mpr
    ⟨_,r.beginning.start,_,r.beginning.finish,r.beginning.ne⟩
  have ht : SafePair G (insert z L) a a :=
    ⟨r.beginning.start,r.beginning.start,fun _ hi _ _ => r.thick _ hi⟩
  have hh := pass_positive (Passage.ident G a a r.core)
  rw [h.left _ _ _ hn (card_le_card r.core) ht (r.div.link r.link)] at hh
  obtain ⟨f,hf⟩ := count_pos hh
  have h₁ := eq_of_subset_of_card_le (r.inside s (hf.enlarge (erase_subset _ _)))
    (by rw [card_image_of_injective _ f.injective,card_insert_of_notMem r.div.away,
      card_insert_of_notMem s.div.away]; exact Nat.add_le_add_right (s.size r
        (h.symm r.net s.net).left) _)
  exact ⟨f,h₁ ▸ hf.copy.image,hf.left⟩

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

private structure Knot (G : SimpleGraph V) (U : Finset V) (a b : V) : Prop where
  net : Network G U a b
  two : (nbr G U a).card = 2
  clear : ∀ i ∈ U, i ≠ a → Linked G (U.erase i)

private lemma Knot.split (r : Knot G U a b) (hg : ¬ HasK4Minor G) (he : ¬ G.Adj a b) :
    ¬ Linked G (innerPair U a b) := by
  intro hl
  obtain ⟨L,R,z,h⟩ := r.net.frontier hg hl r.two.ge he
  have hz := r.clear _ h.div.mid (mem_erase.mp (h.div.left.1 h.div.start)).1.symm
  exact notMem_erase z U (h.div.pass _ (erase_subset _ _) hz
    (h.div.left.1 h.div.start) (h.div.right.1 h.div.finish))

private lemma Linked.misses (hl : Linked G P) (hn : P.Nonempty) (hp : P ⊆ A)
    (ha : ¬ Linked G A) (hw : ∀ i, ¬ Piece G {i} A) : P.card + 1 < A.card := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨B,hb,hL,hB⟩ := component_at G (hp hi)
  have he : B ⊂ A := ⟨hB.1,fun h => ha ((Finset.Subset.antisymm hB.1 h) ▸ hL)⟩
  have h₁ := card_le_card (hl.within hB hp hi hb)
  have h₂ := card_lt_card he
  by_contra! hs
  have h₀ : (A \ B).card = 1 := by rw [card_sdiff_of_subset hB.1]; omega
  obtain ⟨j,hj⟩ := card_eq_one.mp h₀
  exact hw _ (hj ▸ hB.inverse)

private lemma NearTests.panels [Fintype V] (h : NearTests G U a b H T c d) (r : Network G U a b)
    (s : Network H T c d) (hn : ¬ Linked G (innerPair U a b))
    (hw : ∀ i, ¬ Piece G {i} (innerPair U a b)) :
    PanelCounts G (innerPair U a b) a b H (innerPair T c d) c d := by
  intro P hp ht
  obtain ⟨i,hi,_⟩ := ht.1.2.1
  have hk := ht.1.1.misses ⟨_,hi⟩ hp hn hw
  have hp' : P ⊂ innerPair U a b := ⟨hp,fun he => hn ((Finset.Subset.antisymm hp he) ▸ ht.1.1)⟩
  rw [fullPair.mk r.start r.finish,fullPair.mk s.start s.finish]
  refine h _ (fullPair.smaller hp' r.start r.finish) ht.pair ht.1.link (.inl ?_)
  have hP : (fullPair a b P).card = P.card + 2 := by
    have ha : a ∉ P := fun h => r.run.left (hp h)
    have hb : b ∉ P := fun h => r.run.right (hp h)
    simp [fullPair,card_insert_of_notMem,ha,hb,r.ne.symm]
  have he := r.inner_card
  omega

private lemma net_pair (ht : (nbr G U a).card = 2) (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
    (he : G.Adj i a) (he' : G.Adj j a) (hk : k ∈ U) :
    G.Adj k a ↔ k = i ∨ k = j := by
  have eq : nbr G U a = {i,j} := (eq_of_subset_of_card_le
    (insert_subset (mem_filter.mpr ⟨hi,he.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj,he'.symm⟩)))
    (by rw [card_pair hne]; exact ht.le)).symm
  have hh : k ∈ nbr G U a ↔ G.Adj k a := by rw [nbr,mem_filter,and_iff_right hk,G.adj_comm]
  rw [← hh,eq,mem_insert,mem_singleton]

private lemma Network.remote (r : Network G U a b) (hn : ¬ Linked G (innerPair U a b))
    (hw : w ∈ innerPair U a b) :
    ∃ i ∈ U, G.Adj i a ∧ ¬ G.Adj i w := by
  obtain ⟨B,hb,hL,hB⟩ := component_at G hw
  have he : B ⊂ innerPair U a b := ⟨hB.1,fun h => hn ((Finset.Subset.antisymm hB.1 h) ▸ hL)⟩
  obtain ⟨i,hi,hg⟩ := (r.run.step hB.inverse).left_door (sdiff_nonempty.mpr he.2)
  obtain ⟨hi,h₁⟩ := mem_sdiff.mp hi
  exact ⟨i,(inner_iff.mp hi).1,hg,fun h => h₁ (hB.2 _ hb _ hi h.symm)⟩

private structure Ear (G : SimpleGraph V) (U : Finset V) (a b v : V) : Prop where
  net : Network G U a b
  two : (nbr G U a).card = 2
  apart : ¬ G.Adj a b
  piece : Piece G {v} (innerPair U a b)

private lemma Ear.mem (r : Ear G U a b v) : v ∈ U := (inner_iff.mp (r.piece.1 (mem_singleton_self _))).1

private lemma Ear.left (r : Ear G U a b v) : G.Adj v a := by
  obtain ⟨i,hi,he⟩ := (r.net.run.step r.piece).left_door (singleton_nonempty _)
  exact mem_singleton.mp hi ▸ he

private lemma Ear.right (r : Ear G U a b v) : G.Adj v b := by
  obtain ⟨i,hi,he⟩ := (r.net.run.step r.piece).rev.left_door (singleton_nonempty _)
  exact mem_singleton.mp hi ▸ he

private lemma Ear.tip (r : Ear G U a b v) (hi : i ∈ U) : G.Adj i v ↔ i = a ∨ i = b := by
  refine ⟨fun he => ?_,fun h => h.elim (fun e => e.symm ▸ r.left.symm)
    (fun e => e.symm ▸ r.right.symm)⟩
  by_contra! hn
  exact he.ne (mem_singleton.mp (r.piece.2 _ (mem_singleton_self _)
    _ (inner_iff.mpr ⟨hi,hn⟩) he.symm))

private lemma Ear.unique (r : Ear G U a b v) (s : Network H T c d)
    (hn : ¬ Linked H (innerPair T c d)) (m : Moves G U H T f) (ha : f a = c)
    (hb : f b ≠ d) (hi : i ∈ U) (he : G.Adj i a) (he' : G.Adj i b) : i = v := by
  by_contra h
  have hbc : f b ≠ c := by rw [← ha]; exact f.injective.ne r.net.ne.symm
  obtain ⟨j,hj,hc,hw⟩ := s.remote hn (inner_iff.mpr ⟨(m.mem _).mp r.net.finish,hbc,hb⟩)
  obtain ⟨k,rfl⟩ := f.surjective j
  have hk := (m.mem _).mpr hj
  rw [← ha,← m.adj _ hk _ r.net.start,net_pair r.two hi r.mem h he r.left hk] at hc
  rw [← m.adj _ hk _ r.net.finish] at hw
  rcases hc with rfl|rfl
  · exact hw he'
  exact hw r.right

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Ear.matching (r : Ear G U a b v) (s : Knot H T c d)
    (hn : ¬ Linked H (innerPair T c d)) (m : Moves G U H T f) (ha : f a = c)
    (hb : f b ≠ d) (h : NearPoll G U a b H T c d) : ∃ w, Ear H T c d w := by
  have hcd := mt h.chord.mpr r.apart
  by_contra! hno
  have hw (i : V) : ¬ Piece H {i} (innerPair T c d) := fun hi => hno i ⟨s.net,s.two,hcd,hi⟩
  obtain ⟨j,hj⟩ := nonempty_unlinked hn
  have h₁ := (linked_one H j).misses (singleton_nonempty _) (singleton_subset_iff.mpr hj) hn hw
  have hl := (r.net.run.step r.piece).test (singleton_nonempty _) (linked_one _ _)
  have hs : (fullPair a b {v}).card + 1 < U.card := by
    rw [(r.net.run.step r.piece).card_pair,card_singleton,h.size,← s.net.inner_card]
    rw [card_singleton] at h₁
    omega
  have h₂ := fullPair.within r.piece.1 r.net.start r.net.finish
  have h₃ := pass_positive (Passage.ident G a b h₂)
  rw [h.tests _ ⟨h₂,fun hh => by have := card_le_card hh; omega⟩ hl.pair hl.1.link (.inl hs)] at h₃
  obtain ⟨g,hg⟩ := count_pos h₃
  have hz := hg.inside (P := {v}) (by rw [r.net.run.subset r.piece.1])
  obtain ⟨P,hp,hl',hP⟩ := component_at H (hz (mem_image_of_mem _ (mem_singleton_self _)))
  have h₄ := fullPair.sub (mem_singleton_self v) (a := a) (b := b)
  have h₅ := (hg.copy _ h₄ _ (fullPair.here ..)).mp r.left
  have h₆ := (hg.copy _ h₄ _ (fullPair.there ..)).mp r.right
  rw [hg.left] at h₅
  rw [hg.right] at h₆
  have h₇ := h.back.panels s.net r.net hn hw
  obtain ⟨Q,hQ,hQ',_,hsize,e,he⟩ := h₇.take s.net.run r.net.run hP hl' ⟨_,hp⟩
  have h₈ := fullPair.sub hp (a := c) (b := d)
  have h₉ := (he.copy _ h₈ _ (fullPair.here ..)).mp h₅
  have h₁₀ := (he.copy _ h₈ _ (fullPair.there ..)).mp h₆
  rw [he.left] at h₉
  rw [he.right] at h₁₀
  have h₁₁ := he.mid s.net.run (r.net.run.step hQ) hP.1 (mem_image_of_mem _ hp)
  have heq := r.unique s.net hn m ha hb (inner_iff.mp (hQ.1 h₁₁)).1 h₉ h₁₀
  have hsub := hQ'.within r.piece hQ.1 h₁₁ (mem_singleton.mpr heq)
  have hp' : {g v} = P := eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    (by rw [card_singleton]; exact hsize.trans ((card_le_card hsub).trans (card_singleton _).le))
  exact hw _ (hp'.symm ▸ hP)

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

/-- Two consecutive degree two vertices on either side of a. -/
private structure Spur (G : SimpleGraph V) (U : Finset V) (a b v k j : V) : Prop where
  ear : Ear G U a b v
  sep : v ≠ k
  side : k ∈ U
  inner : j ∈ U
  ne : j ≠ b
  off : j ≠ a
  start : G.Adj k a
  last : G.Adj k j
  tip : ∀ i ∈ U, G.Adj i k ↔ i = a ∨ i = j

private lemma Ear.spur (r : Ear G U a b v) (s : Ear H T c d w)
    (m : Moves G U H T f) (ha : f a = c) (hb : f b ≠ d) (hk : f k = w) (hj : f j = d) :
    Spur G U a b v k j := by
  have h₁ := (m.mem k).mpr (hk.symm ▸ s.mem)
  have h₂ := (m.mem j).mpr (hj.symm ▸ s.net.finish)
  have he : G.Adj k j := (m.adj _ h₁ _ h₂).mpr (by rw [hk,hj]; exact s.right)
  have hx : j ≠ a := fun h => s.net.ne (ha.symm.trans (h ▸ hj))
  have hy : j ≠ b := fun h => hb (h ▸ hj)
  refine ⟨r,?_,h₁,h₂,hy,hx,?_,he,?_⟩
  · intro h
    exact ((r.tip h₂).mp (h.symm ▸ he.symm)).elim hx hy
  · rw [m.adj _ h₁ _ r.net.start,hk,ha]; exact s.left
  intro i hi
  rw [m.adj _ hi _ h₁,hk,s.tip ((m.mem _).mp hi),← ha,← hj,f.injective.eq_iff,f.injective.eq_iff]

private lemma Ear.prune (r : Ear G U a b v) : Network G (U.erase v) a b := by
  have he : innerPair (U.erase v) a b = innerPair U a b \ {v} := by
    ext i; simp only [inner_iff,mem_erase,mem_sdiff,mem_singleton]; tauto
  refine ⟨mem_erase.mpr ⟨r.left.ne',r.net.start⟩,mem_erase.mpr ⟨r.right.ne',r.net.finish⟩,?_,?_⟩
  · rw [he]; exact r.net.run.step r.piece.inverse
  rw [he]
  obtain ⟨S,h₁,h₂,h₃,h₄,h₅⟩ := r.net.ext
  exact ⟨S,h₁,h₂,h₃,h₄.mono_right sdiff_subset,h₅⟩

private lemma Spur.kb (r : Spur G U a b v k j) : k ≠ b :=
  fun he => r.ear.apart (he ▸ r.start.symm)

private lemma Spur.skip (r : Spur G U a b v k j) : ¬ G.Adj k b := fun he =>
  ((r.tip _ r.ear.net.finish).mp he.symm).elim r.ear.net.ne.symm r.ne.symm

private lemma Spur.jv (r : Spur G U a b v k j) : j ≠ v := by
  intro he
  exact ((r.ear.tip r.side).mp (he ▸ r.last)).elim r.start.ne r.kb

private lemma Spur.first (r : Spur G U a b v k j) : Exit G (U.erase v) a b k := by
  refine ⟨r.ear.prune,inner_iff.mpr ⟨mem_erase.mpr ⟨r.sep.symm,r.side⟩,r.start.ne,r.kb⟩,?_⟩
  intro i hi
  have h₁ := mem_erase.mp (inner_iff.mp hi).1
  rw [net_pair r.ear.two r.ear.mem r.side r.sep r.ear.left r.start h₁.2,or_iff_right h₁.1]

private lemma Spur.second (r : Spur G U a b v k j) : Exit G ((U.erase v).erase a) k b j := by
  refine ⟨r.first.drop,inner_iff.mpr ⟨mem_erase.mpr
    ⟨r.off,mem_erase.mpr ⟨r.jv,r.inner⟩⟩,r.last.ne',r.ne⟩,?_⟩
  intro i hi
  have h₁ := mem_erase.mp (inner_iff.mp hi).1
  rw [r.tip _ (mem_erase.mp h₁.2).2,or_iff_right h₁.1]

private def kernelPair (U : Finset V) (a v k : V) := ((U.erase v).erase a).erase k

private lemma Spur.core (r : Spur G U a b v k j) : Network G (kernelPair U a v k) j b :=
  r.second.drop

private lemma Spur.size (r : Spur G U a b v k j) : (kernelPair U a v k).card + 3 = U.card := by
  have h₁ := card_erase_add_one r.ear.mem
  have h₂ := card_erase_add_one r.first.net.start
  have h₃ := card_erase_add_one r.second.net.start
  unfold kernelPair
  omega

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

variable {p : V}

private lemma Spur.avoid (r : Spur G U a b v k j) (s : Ear H T c d w)
    (hp : P ⊆ U.erase v) (ha : a ∈ P) (hb : b ∈ P) :
    Passage G P H (T.erase w) a b c d = Passage G P H T a b c d := by
  funext f
  apply propext
  refine ⟨fun h => h.enlarge (erase_subset _ _),fun h => ⟨h.copy,?_,h.left,h.right⟩⟩
  intro i hi
  refine mem_erase.mpr ⟨fun he => ?_,h.sub _ hi⟩
  have h₁ := (h.copy _ hi _ ha).mpr (by rw [he,h.left]; exact s.left)
  have h₂ := (h.copy _ hi _ hb).mpr (by rw [he,h.right]; exact s.right)
  have h₃ := mem_erase.mp (hp hi)
  rw [net_pair r.ear.two r.ear.mem r.side r.sep r.ear.left r.start h₃.2] at h₁
  exact r.skip ((h₁.resolve_left h₃.1) ▸ h₂)

private lemma weak_image (h : Passage K P G (U.erase a) i i b b f)
    (ht : SafePair K P i i) (hb : v ≠ b)
    (hs : ∀ l ∈ U, G.Adj l v ↔ l = a ∨ l = j) (hl : l ∈ P) : f l ≠ v := by
  intro he
  have hx : v ∈ P.image f := he ▸ mem_image_of_mem f hl
  have hh := (ht.across h.copy.image h.left h.right).2.2 v hx hb hb
  have h₁ : nbr G (P.image f) v ⊆ {j} := by
    intro u hu
    obtain ⟨hu,hh⟩ := mem_filter.mp hu
    have hk := mem_erase.mp (h.into (Finset.Subset.refl _) hu)
    exact mem_singleton.mpr (((hs _ hk.2).mp hh.symm).resolve_left hk.1)
  have h₂ := hh.trans (card_le_card h₁)
  rw [card_singleton] at h₂
  omega

private lemma Spur.one (r : Spur G U a b v k j) (ht : SafePair K P i i) :
    Passage K P G (kernelPair U a v k) i i b b = Passage K P G (U.erase a) i i b b := by
  funext f
  apply propext
  have h₁ : kernelPair U a v k ⊆ U.erase a := by
    intro j hj
    have hj' := mem_erase.mp (mem_erase.mp hj).2
    exact mem_erase.mpr ⟨hj'.1,(mem_erase.mp hj'.2).2⟩
  refine ⟨fun h => h.enlarge h₁,fun h => ⟨h.copy,?_,h.left,h.right⟩⟩
  intro l hl
  have hk := mem_erase.mp (h.sub _ hl)
  exact mem_erase.mpr ⟨weak_image h ht r.kb r.tip hl,mem_erase.mpr
    ⟨hk.1,mem_erase.mpr ⟨weak_image h ht r.ear.right.ne (fun _ hi => r.ear.tip hi) hl,hk.2⟩⟩⟩

private lemma Spur.lift [Fintype V] (r : Spur G U a b v k j) (s : Spur H T c d w l p)
    (h : NearTests G U a b H T c d)
    (hp : P ⊆ kernelPair U a v k) (hn : P.card < (kernelPair U a v k).card)
    (ht : SafePair G P j b) (hl : Linked G P) :
    tally (Passage G P G (kernelPair U a v k) j b j b) =
      tally (Passage G P H (kernelPair T c w l) j b p d) := by
  have hs : insert k P ⊆ (U.erase v).erase a :=
    insert_subset r.second.net.start (hp.trans (erase_subset _ _))
  have hs' := insert_subset r.first.net.start (hs.trans (erase_subset _ _))
  have h₁ : (insert a (insert k P)).card + 1 < U.card := by
    rw [card_insert_of_notMem (show a ∉ insert k P from fun hh => (mem_erase.mp (hs hh)).1 rfl),
      card_insert_of_notMem (show k ∉ P from fun hh => (mem_erase.mp (hp hh)).1 rfl)]
    have hh := r.size
    omega
  have h₂ : insert a (insert k P) ⊂ U :=
    ⟨hs'.trans (erase_subset _ _),fun hh => by have := card_le_card hh; omega⟩
  have hl' := hl.insert_vertex ht.1 r.second.sole.edge
  have ht' := r.second.wider hp ht hl
  have hm := r.first.wider hs ht' hl'
  have hh := h _ h₂ hm (hl'.insert_vertex ht'.1 r.first.sole.edge) (.inl h₁)
  unfold kernelPair
  rw [r.second.ratio r.second Iff.rfl hp ht.1 ht.2.1,
    r.second.ratio s.second (iff_of_false r.skip s.skip) hp ht.1 ht.2.1,
    r.first.ratio r.first Iff.rfl hs ht'.1 ht'.2.1,
    r.first.ratio s.first (iff_of_false r.ear.apart s.ear.apart) hs ht'.1 ht'.2.1,
    r.avoid r.ear hs' hm.1 hm.2.1,r.avoid s.ear hs' hm.1 hm.2.1,hh]

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma BothPoll.flip_solve (h : BothPoll G U a b H T c d) (r : Network G U a b)
    (s : Network H T c d) (hg : ¬ HasK4Minor G) (hh : ¬ HasK4Minor H)
    (m : OnePoll G U b H T d) (k : OrderedIso G U a b H T d c) :
    OrderedIso G U a b H T c d := by
  obtain ⟨f,hf,ha,hb⟩ := k
  have l : OnePoll G U a H T c := by
    have h₁ : OrderedIso G U a a H T d d := ⟨f,hf,ha,ha⟩
    have h₂ : OrderedIso G U b b H T c c := ⟨f,hf,hb,hb⟩
    intro K P i hn hs ht hl
    rw [h₁.post,← h₂.post,m _ _ _ hn hs ht hl]
  have he : U.card = T.card := by rw [← hf.image,card_image_of_injective _ f.injective]
  have hc : G.Adj a b ↔ H.Adj c d := by
    rw [hf.adj _ r.start _ r.finish,ha,hb,H.adj_comm]
  have hp : Poll G U a b H T c d := ⟨he,hc,h,h.rev.avoid l r.finish r.ne.symm s.ne.symm,
    h.avoid m r.start r.ne s.ne⟩
  exact hp.recover r s hg hh

omit [Fintype V] in
private lemma Network.edge_exit (r : Network G U a b) (ht : (nbr G U a).card = 2)
    (he : G.Adj a b) : ∃ v, Exit G U a b v := by
  have h₁ : (nbr G (innerPair U a b) a).card = 1 := by
    have h := degree_erase G U a a r.start
    have k := degree_erase G (U.erase a) b a (mem_erase.mpr ⟨r.ne.symm,r.finish⟩)
    rw [if_pos he] at k
    simp only [SimpleGraph.irrefl,if_false] at h
    unfold innerPair
    omega
  obtain ⟨v,hv⟩ := card_eq_one.mp h₁
  have hv' := mem_filter.mp (show v ∈ nbr G (innerPair U a b) a by rw [hv]; simp)
  exact ⟨v,r,hv'.1,fun i hi => ⟨fun hh => mem_singleton.mp
    (hv ▸ (show i ∈ nbr G (innerPair U a b) a from mem_filter.mpr ⟨hi,hh.symm⟩)),
    fun h => h.symm ▸ hv'.2.symm⟩⟩

private lemma NearPoll.first (h : NearPoll G U a b H T c d) (he : G.Adj a b)
    (r : Exit G U a b v) (s : Exit H T c d w)
    (hp : P ⊆ U.erase a) (hp' : P.card < (U.erase a).card)
    (ht : SafePair G P v b) (hl : Linked G P) :
    tally (Passage G P G (U.erase a) v b v b) = tally (Passage G P H (T.erase c) v b w d) := by
  have hcard : (insert a P).card < U.card := by
    rw [card_insert_of_notMem (show a ∉ P from fun ha => (mem_erase.mp (hp ha)).1 rfl),
      ← card_erase_add_one r.net.start]
    exact Nat.add_lt_add_right hp' _
  have hs : insert a P ⊂ U := ⟨insert_subset r.net.start (hp.trans (erase_subset _ _)),
    fun hh => hcard.not_ge (card_le_card hh)⟩
  have hh := h.tests _ hs (r.wider hp ht hl) (hl.insert_vertex ht.1 r.sole.edge)
    (.inr (at_least_two (mem_insert_of_mem ht.1) (mem_insert_of_mem ht.2.1) r.ne
      r.sole.edge.symm he))
  rw [r.ratio r Iff.rfl hp ht.1 ht.2.1,r.ratio s h.chord hp ht.1 ht.2.1,hh]

private lemma NearPoll.adjacent (h : NearPoll G U a b H T c d) (r : Network G U a b)
    (s : Network H T c d) (hg : ¬ HasK4Minor G) (hh : ¬ HasK4Minor H)
    (ht : (nbr G U a).card = 2) (ht' : (nbr H T c).card = 2)
    (m : Moves G U H T f) (ha : f a = c) (he : G.Adj a b) :
    OrderedIso G U a b H T c d := by
  by_cases hb : f b = d
  · exact ⟨f,m,ha,hb⟩
  have he' := h.chord.mp he
  obtain ⟨v,hv⟩ := r.edge_exit ht he
  obtain ⟨w,hw⟩ := s.edge_exit ht' he'
  have k := m.erase ha
  have h₁ : f b = w := by
    have h₁ := (m.adj _ r.start _ r.finish).mp he
    rw [ha,hw.off ((k.mem _).mp hv.drop.finish)] at h₁
    exact h₁.resolve_right (fun h => hb h.1)
  have h₂ : f v = d := by
    have h₂ := (m.adj _ r.start _ (mem_erase.mp hv.inside).2).mp hv.sole.edge.symm
    rw [ha,hw.off ((k.mem _).mp hv.inside)] at h₂
    exact (h₂.resolve_left (fun h => hv.ne (f.injective (h.trans h₁.symm)))).1
  refine hv.restore hw h.chord h.size (BothPoll.flip_solve ?_ hv.drop hw.drop hg hh h.right
    ⟨f,k,h₂,h₁⟩)
  intro K S i j _ hS hs hl
  have h' := h.symm r.start s.start
  have heq : (T.erase c).card = (U.erase a).card := by
    rw [card_erase_of_mem s.start,card_erase_of_mem r.start,h.size]
  exact count_both hs hl (fun _ hp eq => h.first he hv hw hp (eq.symm ▸ hS))
    (fun _ hp eq => h'.first he' hw hv hp (by rw [heq,eq]; exact hS))

end

section

open Finset

variable {V : Type} {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d w : V} {P Q S T L R : Finset V}

variable {v k l : V} {K J : SimpleGraph V} {e t : V ≃ V} {X Y : Finset V}

variable {p : V}

private lemma Ear.restore (r : Ear G U a b v) (s : Ear H T c d w)
    (h : OrderedIso G (U.erase v) a b H (T.erase w) c d) : OrderedIso G U a b H T c d := by
  obtain ⟨f,hf,ha,hb⟩ := h
  have he (i) (hi : i ∈ U.erase v) : G.Adj v i ↔ H.Adj w (f i) := by
    rw [G.adj_comm,H.adj_comm,r.tip (mem_erase.mp hi).2,
      s.tip (mem_erase.mp ((hf.mem _).mp hi)).2,← ha,← hb,f.injective.eq_iff,f.injective.eq_iff]
  obtain ⟨e,he,_,hg⟩ := hf.grow (notMem_erase _ _) (notMem_erase _ _) he
  rw [insert_erase r.mem,insert_erase s.mem] at he
  exact ⟨e,he,(hg _ r.prune.start).trans ha,(hg _ r.prune.finish).trans hb⟩

private lemma Moves.flip_pair
    (m : Moves G U H T f) (ha : f a = c) (hv : f v = l) (hk : f k = w)
    (hj : f j = d) (hb : f b = p) :
    OrderedIso G (kernelPair U a v k) j b H (kernelPair T c w l) d p := by
  have hm := ((m.erase hv).erase ha).erase hk
  have he : ((T.erase l).erase c).erase w = kernelPair T c w l := by
    ext i; simp only [kernelPair,mem_erase]; tauto
  exact ⟨f,he ▸ hm,hj,hb⟩

private lemma Spur.solve [Fintype V] (r : Spur G U a b v k j) (s : Spur H T c d w l p)
    (h : NearPoll G U a b H T c d) (hg : ¬ HasK4Minor G) (hh : ¬ HasK4Minor H)
    (m : OrderedIso G (kernelPair U a v k) j b H (kernelPair T c w l) d p) :
    OrderedIso G U a b H T c d := by
  have h' := h.symm r.ear.net.start s.ear.net.start
  have h₁ : (U.erase v).card = (T.erase w).card := by
    rw [card_erase_of_mem r.ear.mem,card_erase_of_mem s.ear.mem,h.size]
  have h₂ : ((U.erase v).erase a).card = ((T.erase w).erase c).card := by
    rw [card_erase_of_mem r.first.net.start,card_erase_of_mem s.first.net.start,h₁]
  refine r.ear.restore s.ear (r.first.restore s.first h.chord h₁
    (r.second.restore s.second (iff_of_false r.skip s.skip) h₂
      (BothPoll.flip_solve (U := kernelPair U a v k) (T := kernelPair T c w l)
        ?_ r.core s.core hg hh ?_ m)))
  · intro K S i z _ hS ht hl
    have eq : (kernelPair T c w l).card = (kernelPair U a v k).card :=
      Nat.add_right_cancel (s.size.trans (h.size.symm.trans r.size.symm))
    exact count_both ht hl (fun _ hp he => r.lift s h.tests hp (he.symm ▸ hS))
      (fun _ hp he => s.lift r h'.tests hp (by rw [he,eq]; exact hS))
  intro K S i hn hs ht hl
  have h₀ := r.size
  have h₃ := card_erase_add_one r.ear.net.start
  rw [r.one ht,s.one ht,h.right _ _ _ hn (by omega) ht hl]

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

private lemma Ear.solve (r : Ear G U a b v) (s : Knot H T c d)
    (h : NearPoll G U a b H T c d) (hg : ¬ HasK4Minor G) (hh : ¬ HasK4Minor H)
    (m : Moves G U H T f) (ha : f a = c) (hb : f b ≠ d) :
    OrderedIso G U a b H T c d := by
  obtain ⟨w,hw⟩ := r.matching s (s.split hh (mt h.chord.mpr r.apart)) m ha hb h
  have h₁ : f.symm d ≠ b := fun he => hb (f.symm_apply_eq.mp he).symm
  have h₂ := r.spur hw m ha hb (f.apply_symm_apply w) (f.apply_symm_apply d)
  have h₃ := hw.spur r m.inverse (f.symm_apply_eq.mpr ha.symm) h₁
    (f.symm_apply_apply v) (f.symm_apply_apply b)
  exact h₂.solve h₃ h hg hh (m.flip_pair ha rfl (f.apply_symm_apply w) (f.apply_symm_apply d) rfl)

private lemma NearPoll.knot (h : NearPoll G U a b H T c d) (r : Knot G U a b)
    (s : Knot H T c d) (hg : ¬ HasK4Minor G) (hh : ¬ HasK4Minor H)
    (m : Moves G U H T f) (ha : f a = c) :
    OrderedIso G U a b H T c d := by
  by_cases hb : f b = d
  · exact ⟨f,m,ha,hb⟩
  by_cases he : G.Adj a b
  · exact h.adjacent r.net s.net hg hh r.two s.two m ha he
  have he' := mt h.chord.mpr he
  by_cases h₁ : ∀ v, ¬ Piece G {v} (innerPair U a b)
  swap
  · push Not at h₁
    obtain ⟨v,hv⟩ := h₁
    exact Ear.solve ⟨r.net,r.two,he,hv⟩ s h hg hh m ha hb
  by_cases h₂ : ∀ w, ¬ Piece H {w} (innerPair T c d)
  swap
  · push Not at h₂
    obtain ⟨w,hw⟩ := h₂
    exact (Ear.solve ⟨s.net,s.two,he',hw⟩ r (h.symm r.net.start s.net.start)
      hh hg m.inverse (f.symm_apply_eq.mpr ha.symm)
        (fun he => hb (f.symm_apply_eq.mp he).symm)).symm
  have h₃ := h.tests.panels r.net s.net (r.split hg he) h₁
  have h₄ := h.back.panels s.net r.net (s.split hh he') h₂
  have hsize := Nat.add_right_cancel (r.net.inner_card.trans (h.size.trans s.net.inner_card.symm))
  have ho := h₃.resolve h₄ r.net.run s.net.run hsize h.chord
  rwa [fullPair.mk r.net.start r.net.finish,fullPair.mk s.net.start s.net.finish] at ho

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ f g : V ≃ V}
  {u x y z i j : V} {U A B C D : Finset V}

variable {a b c d : V} {P Q S T L R : Finset V} {K : SimpleGraph V} {e t : V ≃ V}

variable {v w k l : V} {J : SimpleGraph V} {X Y : Finset V}

omit [Fintype V] in
private lemma HeadBlock.knot (r : HeadBlock G U L R a b z) (ht : (nbr G U a).card = 2) :
    Knot G (insert z L) a z :=
  ⟨r.beginning,Nat.le_antisymm ((card_le_card (nbr_le _ _ r.div.side)).trans ht.le) r.deg,
    fun _ hi => r.robust hi⟩

private lemma HighPoll.close (h : HighPoll G U a b H T c d)
    (r : HeadBlock G U L R a b z) (s : HeadBlock H T X Y c d w)
    (hg : ¬ HasK4Minor G) (hh : ¬ HasK4Minor H)
    (ha : (nbr G U a).card = 2) (hc : (nbr H T c).card = 2)
    (k : NearPoll G U a b H T c d) : OrderedIso G U a b H T c d := by
  by_contra hn
  have h' := h.symm r.net s.net
  have p := h.path r s hg hh hn
  have q := h'.path s r hh hg fun he => hn he.symm
  have he : (insert z R).card = (insert w Y).card := by
    have h₁ := r.total
    rw [Nat.le_antisymm (r.size s h.left) (s.size r h'.left),h.size] at h₁
    exact Nat.add_right_cancel (h₁.trans s.total.symm)
  obtain ⟨f,hf,hf'⟩ := h.rooted r s
  have h₁ := (r.tipped p).peel (s.tipped q) k he
  exact hn (r.glue s h.size (h₁.knot (r.knot ha) (s.knot hc) hg hh hf hf')
    (p.equate q he))

private lemma Aligned.close_pair (h : Aligned G H σ U u x) (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (r : PairRoot G u x a b) (hc : Robust G u)
    (ha : (nbr G (shell G x)ᶜ a).card = 2) (hb : (nbr G (shell G x)ᶜ b).card ≤ 1) :
    Nonempty (G ≃g H) := by
  have h₁ := total_neighbors G (shell G x) a
  have h₂ := total_neighbors G (shell G x) b
  rw [r.side_degree] at h₁
  obtain ⟨c,d,k⟩ := h.contrast r (by omega)
  have s := k.right
  have r' : Stand G U u x a b := ⟨r,h.part⟩
  have s' : Stand H U u x c d := ⟨s,h.part⟩
  have hc' := h.robust hc
  by_contra hn
  have hl := h.remains hm hc r.degree hn
  have hl' := h.flip.remains hm' hc' s.degree (fun ⟨e⟩ => hn ⟨e.symm⟩)
  have ha' := k.left_card.symm.trans ha
  have hp := h.high_poll r' s' k.edge hl hl' ha.ge hb ha'.ge (k.right_card.ge.trans hb)
  obtain ⟨L,R,z,m⟩ := r'.start_block hc hm hl ha.ge
  obtain ⟨X,Y,w,n⟩ := s'.start_block hc' hm' hl' ha'.ge
  have hk := h.near k hp m.net n.net
  obtain ⟨f,hf,h₃⟩ := hp.close m n (noChord.excluded hm _ _) (noChord.excluded hm' _ _)
    (by rw [(noChord.outside G U a b).1,r'.inner,ha])
    (by rw [(noChord.outside H U c d).1,s'.inner,ha']) hk
  exact hn (r'.up s' (noChord.inside _ _ _) (noChord.inside _ _ _) k.edge ⟨f,hf,.inl h₃⟩)

private lemma Aligned.unequal (h : Aligned G H σ U u x) (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (r : PairRoot G u x a b) (hc : Robust G u)
    (hgap : (G.neighborSet b).ncard < (G.neighborSet a).ncard) :
    Nonempty (G ≃g H) := by
  by_cases hs : (G.neighborSet b).ncard + 2 ≤ (G.neighborSet a).ncard
  · exact h.spread hm hm' r hc hs
  have h₁ := total_neighbors G (shell G x) a
  have h₂ := total_neighbors G (shell G x) b
  rw [r.side_degree] at h₁
  by_cases hb : 2 ≤ (nbr G (shell G x)ᶜ b).card
  · exact h.heavy hm hm' r hc (by omega) hb
  have r' : Stand G U u x a b := ⟨r,h.part⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nbr G (shell G x)ᶜ a).card by omega)
  have hn : (innerPair U a b).Nonempty := by rw [r'.inner]; exact ⟨_,(mem_filter.mp hi).1⟩
  obtain ⟨j,hj,he⟩ := (r'.network hc).run.rev.left_door hn
  rw [r'.inner] at hj
  have h₃ : 0 < (nbr G (shell G x)ᶜ b).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,he.symm⟩⟩
  exact h.close_pair hm hm' r hc (by omega) (by omega)

/-- A single leaf attached at a degree two vertex of a two-connected
graph is reconstructible if that vertex has neighbors of different degrees. -/
theorem unequal_pair_reconstruction (hn : 5 ≤ Fintype.card V)
    (hd : SameDeck G H) (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (hu : (G.neighborSet u).ncard = 1) (hx : G.Adj u x)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (ht : (G.neighborSet x).ncard = 3)
    (hc : ∀ v ≠ u, (G.induce {i | i ≠ u ∧ i ≠ v}).Connected)
    (hs : ∃ a ≠ u, ∃ b ≠ u, G.Adj x a ∧ G.Adj x b ∧
      (G.neighborSet b).ncard < (G.neighborSet a).ncard) :
    Nonempty (G ≃g H) := by
  obtain ⟨_,h⟩ := match_deck (by omega) hd
  obtain ⟨z,hz⟩ := exists_parent hu
  have he := (hz x).mp hx
  subst z
  obtain ⟨_,_,⟨e⟩,ha⟩ := h.pin_support hz hmin
  obtain ⟨a,ha',b,hb',h₁,h₂,hgap⟩ := hs
  have hab : a ≠ b := by rintro rfl; omega
  have hsub : ({a,b} : Finset V) ⊆ pins G u x := insert_subset (pins_mem.mpr ⟨ha',h₁⟩)
    (singleton_subset_iff.mpr (pins_mem.mpr ⟨hb',h₂⟩))
  have r : PairRoot G u x a b :=
    ⟨hz,hab,(eq_of_subset_of_card_le hsub (by rw [hz.pins_card ht,card_pair hab])).symm⟩
  have hc' : Robust G u := by
    intro v hv
    apply connected_linked
    have h₁ := hc v hv
    rwa [outside_connected] at h₁
  obtain ⟨k⟩ := ha.unequal hm (fun h => hm' (b1_minor_of_embedding e.toEmbedding h)) r hc' hgap
  exact ⟨k.trans e⟩

end

section

open Finset

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ : V ≃ V}
  {u x a b : V} {U : Finset V}

private lemma Aligned.low_pin (h : Aligned G H σ U u x) (hi : a ∈ U)
    (h₂ : (G.neighborSet a).ncard ≤ 2) (ha : G.Adj x a) : H.Adj x a := by
  by_contra hn
  have he : nbr G (univ.erase x) a = nbr H (univ.erase x) a := by
    ext i
    rw [nbr,nbr,mem_filter,mem_filter]
    exact and_congr_right fun h' => h.agree a (mem_univ _) ((h.part _).mp hi).2 i
      (mem_univ _) (mem_erase.mp h').1
  have h₁ := degree_out G a x
  have h₃ := degree_out H a x
  rw [if_pos ha.symm,he] at h₁
  rw [if_neg (mt SimpleGraph.Adj.symm hn)] at h₃
  have := h.two hi
  omega

private lemma Aligned.low_pins (h : Aligned G H σ U u x) (r : PairRoot G u x a b)
    (ha : (G.neighborSet a).ncard ≤ 2) (hb : (G.neighborSet b).ncard ≤ 2) :
    Nonempty (G ≃g H) := by
  have s : Stand G U u x a b := ⟨r,h.part⟩
  have keep (i) (he : G.Adj x i) : H.Adj x i := by
    by_cases hi : i = u
    · rw [hi]; exact h.leaf'.edge.symm
    have hi' := (h.part i).mpr ⟨hi,he.ne'⟩
    rcases (s.contact hi').mp he with e|e
    · exact h.low_pin hi' (e.symm ▸ ha) he
    exact h.low_pin hi' (e.symm ▸ hb) he
  apply h.deck.iso_of_edges (Equiv.refl V)
  intro i j hij
  change H.Adj i j
  by_cases hi : i = x
  · subst i; exact keep _ hij
  by_cases hj : j = x
  · subst j; exact (keep _ hij.symm).symm
  exact (h.agree _ (mem_univ _) hi _ (mem_univ _) hj).mp hij

private lemma Aligned.triangle (h : Aligned G H σ U u x) (r : PairRoot G u x a b)
    (hc : Robust G u) (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (hn : ¬ Nonempty (G ≃g H)) : (G.neighborSet a).ncard = 3 ∧ G.Adj a b := by
  have he : (G.neighborSet a).ncard = (G.neighborSet b).ncard :=
    le_antisymm (le_of_not_gt fun ht => hn (h.unequal hm hm' r hc ht))
      (le_of_not_gt fun ht => hn (h.unequal hm hm' r.rev hc ht))
  have h₀ : 3 ≤ (G.neighborSet a).ncard := by
    by_contra! ht
    exact hn (h.low_pins r (by omega) (by omega))
  have h₁ := total_neighbors G (shell G x) a
  have h₂ := total_neighbors G (shell G x) b
  rw [← r.side_degree] at h₂
  rw [r.shell_degree] at h₁ h₂
  by_cases hab : G.Adj a b
  · rw [if_pos hab] at h₁ h₂
    refine ⟨?_,hab⟩
    by_contra hne
    exact hn (h.heavy hm hm' r hc (by omega) (by omega))
  rw [if_neg hab] at h₁ h₂
  exact (hn (h.heavy hm hm' r hc (by omega) (by omega))).elim

/-- If deleting the leaf gives a two-connected graph, a counterexample at
a degree-three support must have connected exterior and a triangle whose
three vertices all have degree three. -/
theorem robust_pair_reconstruction (hn : 5 ≤ Fintype.card V)
    (hd : SameDeck G H) (hm : ¬ HasK4Minor G) (hm' : ¬ HasK4Minor H)
    (hu : ∀ i, G.Adj u i ↔ i = x)
    (hmin : ∀ i ≠ u, 2 ≤ (G.neighborSet i).ncard)
    (ht : (G.neighborSet x).ncard = 3)
    (hc : ∀ v ≠ u, (G.induce {i | i ≠ u ∧ i ≠ v}).Connected)
    (hs : ¬ ((G.induce {i | i ≠ x ∧ ¬ G.Adj x i}).Connected ∧
      ∀ a ≠ u, ∀ b ≠ u, a ≠ b → G.Adj x a → G.Adj x b →
        (G.neighborSet a).ncard = 3 ∧ G.Adj a b)) : Nonempty (G ≃g H) := by
  have hz : LeafAt G u x := hu
  by_contra hno
  apply hs
  refine ⟨Classical.byContradiction fun hh =>
    hno (two_channel_reconstruction hn hd hm hz.deg hz.edge hmin ht hc hh),?_⟩
  intro a ha b hb hab h₁ h₂
  have hsub : ({a,b} : Finset V) ⊆ pins G u x := insert_subset (pins_mem.mpr ⟨ha,h₁⟩)
    (singleton_subset_iff.mpr (pins_mem.mpr ⟨hb,h₂⟩))
  have r : PairRoot G u x a b :=
    ⟨hz,hab,(eq_of_subset_of_card_le hsub (by rw [hz.pins_card ht,card_pair hab])).symm⟩
  have hc' : Robust G u := by
    intro v hv
    apply connected_linked
    have hconn := hc v hv
    rwa [outside_connected] at hconn
  obtain ⟨_,h⟩ := match_deck (by omega) hd
  obtain ⟨_,_,⟨e⟩,h'⟩ := h.pin_support hz hmin
  exact h'.triangle r hc' hm (fun h => hm' (b1_minor_of_embedding e.toEmbedding h))
    fun ⟨f⟩ => hno ⟨f.trans e⟩

end

end LeafRec
end
end OMA.LeafPairs

theorem OMA.solution : OMA.R_mse_23945_c2_R1_H1_R1.H3 := by
  intro V _ hn G H hm hm' hd _ _ _ _ _ u x hu hmin ht hc hs
  exact OMA.LeafPairs.LeafRec.robust_pair_reconstruction hn hd hm hm' hu hmin ht hc hs

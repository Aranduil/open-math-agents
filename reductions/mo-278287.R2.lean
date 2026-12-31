import OMAStatements.S_mo_278287
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.WellFoundedSet

-- Reduction mo-278287.R2, odd minors and deletion to bipartite graphs
-- Credit: @maxlattwesen
-- For the sequence viewpoint compare mo-278287.R1.H1.R1 and the notes of @alinamuliak.
-- All proofs below are supplied directly.

namespace OMA.R_mo_278287_R2
open OMA.S_mo_278287

/-- Finite-label ordinary graph minor theorem, needed only for bipartite graphs.
A target vertex needs one equally labelled representative in its branch.
The predicate implication states that each branch is connected. -/
def H1 : Prop :=
  ∀ (L : Type) [Finite L] (n : ℕ → ℕ)
    (G : ∀ i, SimpleGraph (Fin (n i))) (a : ∀ i, Fin (n i) → L),
    (∀ i, ∃ b : Fin (n i) → Bool, ∀ x y, (G i).Adj x y → b x ≠ b y) →
    ∃ i j, i < j ∧ ∃ (S : Set (Fin (n j))) (q : S → Fin (n i)),
      (∀ x, ∃ u, q u = x ∧ a j u.val = a i x) ∧
      (∀ P : S → Prop, (∀ u v, q u = q v → (G j).Adj u.val v.val → P u → P v) →
        ∀ u v, q u = q v → P u → P v) ∧
      (∀ x y, (G i).Adj x y → ∃ u v, q u = x ∧ q v = y ∧ (G j).Adj u.val v.val)

/-- The residual sequence problem. All terms are connected and exclude
one fixed odd clique. The collection of all their odd minors with strictly
fewer vertices is well-quasi-ordered. Making a term bipartite requires
deleting more vertices than the entire preceding term contains, starting
with the excluded clique size for the first term. -/
def H2 : Prop :=
  ∀ (t : ℕ) (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
    (∀ i, ¬ IsOddMinor (⊤ : SimpleGraph (Fin t)) (G i)) →
    (∀ i, (G i).Connected) →
    (∀ g : ℕ → (m : ℕ) × SimpleGraph (Fin m),
      (∀ j, ∃ i, (g j).1 < n i ∧ IsOddMinor (g j).2 (G i)) →
      ∃ i j, i < j ∧ IsOddMinor (g i).2 (g j).2) →
    (∀ i, ∀ (S : Finset (Fin (n i))), S.card ≤ (if i = 0 then t else n (i-1)) →
      ∀ b : Fin (n i) → Bool,
      ∃ x y, x ∉ S ∧ y ∉ S ∧ (G i).Adj x y ∧ b x = b y) →
    ∃ i j, i < j ∧ IsOddMinor (G i) (G j)

variable {A B C X : Type}

/-- From a cut quotient to branch sets. Connectivity is expressed by
propagation of a predicate, so that subsequent fibre substitutions can
be carried out without repeatedly converting walks. -/
lemma branches {H : SimpleGraph A} {G : SimpleGraph B} (h : IsOddMinor H G) :
    ∃ (S : Set B) (q : S → A) (c : S → Bool),
      Function.Surjective q ∧
      (∀ P : S → Prop, (∀ u v, q u = q v → G.Adj u.val v.val → c u ≠ c v → P u → P v) →
        ∀ u v, q u = q v → P u → P v) ∧
      (∀ x y, H.Adj x y → ∃ u v, q u = x ∧ q v = y ∧ G.Adj u.val v.val ∧ c u = c v) := by
  obtain ⟨S,J,c,q,hJ,hs,hq,he⟩ := h
  refine ⟨S,q,c,hs,?_,?_⟩
  · intro P hp u v huv pu
    have hw := (SimpleGraph.reachable_iff_reflTransGen ..).mp ((hq u v).mp huv)
    clear huv
    induction hw with
    | refl => exact pu
    | tail _ ha ih =>
      exact hp _ _ ((hq _ _).mpr ha.reachable) (hJ ha.1) ha.2 ih
  · intro x y hxy
    obtain ⟨hne,u,v,rfl,rfl,hj⟩ := (he x y).mp hxy
    refine ⟨u,v,rfl,rfl,hJ hj,?_⟩
    by_contra hc
    exact hne ((hq u v).mpr (SimpleGraph.Adj.reachable (G := cutSubgraph J c) ⟨hj,hc⟩))

/-- Keep only bichromatic internal edges and those monochromatic links
needed for target adjacencies. -/
lemma odd_of_branches {H : SimpleGraph A} {G : SimpleGraph B}
    (e : X → B) (hi : Function.Injective e) (q : X → A) (c : X → Bool)
    (hs : Function.Surjective q)
    (hp : ∀ P : X → Prop, (∀ u v, q u = q v → G.Adj (e u) (e v) → c u ≠ c v → P u → P v) →
      ∀ u v, q u = q v → P u → P v)
    (he : ∀ x y, H.Adj x y → ∃ u v, q u = x ∧ q v = y ∧ G.Adj (e u) (e v) ∧ c u = c v) :
    IsOddMinor H G := by
  let S := Set.range e
  let f : X ≃ S := Equiv.ofInjective e hi
  let Q (u : S) := q (f.symm u)
  let D (u : S) := c (f.symm u)
  have hQ (x : X) : Q (f x) = q x := by simp [Q]
  have hD (x : X) : D (f x) = c x := by simp [D]
  let J : SimpleGraph S := {
    Adj := fun u v ↦ G.Adj u.val v.val ∧
      ((Q u = Q v ∧ D u ≠ D v) ∨ (H.Adj (Q u) (Q v) ∧ D u = D v))
    symm := by
      constructor
      rintro x y ⟨g,h⟩
      exact ⟨g.symm,h.imp (fun t ↦ ⟨t.1.symm,t.2.symm⟩) (fun t ↦ ⟨t.1.symm,t.2.symm⟩)⟩
    loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ }
  refine ⟨S,J,D,Q,fun _ _ h ↦ h.1,hs.comp f.symm.surjective,?_,?_⟩
  · intro u v
    constructor
    · intro huv
      have hr := hp (fun x ↦ (cutSubgraph J D).Reachable u (f x)) (by
        intro x y hxy hG hc hx
        apply hx.trans
        apply SimpleGraph.Adj.reachable
        refine ⟨⟨hG,Or.inl ⟨?_,?_⟩⟩,?_⟩
        · rwa [hQ,hQ]
        · rwa [hD,hD]
        · rwa [hD,hD]) (f.symm u) (f.symm v) huv
      simpa using hr (by simp)
    · intro h
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | tail _ ha ih =>
        apply ih.trans
        exact ha.1.2.elim (fun h ↦ h.1) (fun h ↦ (ha.2 h.2).elim)
  · intro x y
    constructor
    · intro hxy
      obtain ⟨u,v,rfl,rfl,hg,hc⟩ := he _ _ hxy
      refine ⟨hxy.ne,f u,f v,hQ _,hQ _,hg,Or.inr ⟨?_,?_⟩⟩
      · rwa [hQ,hQ]
      · rwa [hD,hD]
    · rintro ⟨hne,u,v,rfl,rfl,hj⟩
      exact hj.2.elim (fun h ↦ (hne h.1).elim) (fun h ↦ h.1)

lemma odd_subgraph {H G : SimpleGraph A} (h : H ≤ G) : IsOddMinor H G := by
  apply odd_of_branches (id : A → A) Function.injective_id id (fun _ ↦ false) Function.surjective_id
  · intro P _ u v he
    exact Eq.mp (congrArg P he)
  · exact fun x y he ↦ ⟨x,y,rfl,rfl,h he,rfl⟩

lemma odd_mono {H F : SimpleGraph A} {G : SimpleGraph B} (h : H ≤ F)
    (hF : IsOddMinor F G) : IsOddMinor H G := by
  obtain ⟨S,q,c,hs,hp,he⟩ := branches hF
  exact odd_of_branches Subtype.val Subtype.val_injective q c hs hp (fun x y hxy ↦ he x y (h hxy))

/-- Compose the two quotient maps over the surviving intermediate vertices.
The exclusive-or colouring keeps both levels of internal edges bichromatic. -/
lemma odd_trans {A B C : Type} {F : SimpleGraph A} {G : SimpleGraph B} {H : SimpleGraph C}
    (hFG : IsOddMinor F G) (hGH : IsOddMinor G H) : IsOddMinor F H := by
  obtain ⟨S,q,c,sq,pq,eq⟩ := branches hFG
  obtain ⟨T,r,d,sr,pr,er⟩ := branches hGH
  let Z := {z : T // r z ∈ S}
  let f (z : Z) : S := ⟨r z.val,z.property⟩
  let e (z : Z) : C := z.val.val
  let b (z : Z) := d z.val ^^ c (f z)
  have hei : Function.Injective e :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have sf : Function.Surjective f := by
    rintro ⟨u,hu⟩
    obtain ⟨z,rfl⟩ := sr u
    exact ⟨⟨z,hu⟩,rfl⟩
  have link (u v : S) (h : G.Adj u.val v.val) :
      ∃ x y : Z, f x = u ∧ f y = v ∧ H.Adj (e x) (e y) ∧ d x.val = d y.val := by
    obtain ⟨x,y,hx,hy,ha,hd⟩ := er _ _ h
    exact ⟨⟨x,hx.symm ▸ u.property⟩,⟨y,hy.symm ▸ v.property⟩,Subtype.ext hx,Subtype.ext hy,ha,hd⟩
  refine odd_of_branches e hei (q ∘ f) b (sq.comp sf) ?_ ?_
  · intro P hp x y hxy hx
    have inner (a a' : Z) (he : f a = f a') (ha : P a) : P a' := by
      have h := pr (fun z ↦ ∀ hz : r z ∈ S, P ⟨z,hz⟩) (by
        intro u v huv hH hd hu hv
        let z : Z := ⟨u,huv.symm ▸ hv⟩
        let w : Z := ⟨v,hv⟩
        have hzw : f z = f w := Subtype.ext huv
        apply hp z w (congrArg q hzw) hH _ (hu z.property)
        dsimp only [b]
        rw [hzw, Ne, Bool.xor_left_inj]
        exact hd) a.val a'.val (congrArg Subtype.val he) (fun _ ↦ ha)
      exact h a'.property
    have h := pq (fun u ↦ ∀ z, f z = u → P z) (by
      intro u v huv he hc hu z hz
      obtain ⟨i,j,hi,hj,hh,hd⟩ := link u v he
      apply inner j z (hj.trans hz.symm)
      apply hp i j _ hh _ (hu i hi)
      · simpa only [Function.comp_apply,hi,hj] using huv
      · dsimp only [b]
        rwa [hd,hi,hj,Ne,Bool.xor_right_inj]) (f x) (f y) hxy
    exact h (fun z hz ↦ inner x z hz.symm hx) y rfl
  · intro a a' ha
    obtain ⟨u,v,rfl,rfl,hg,hc⟩ := eq _ _ ha
    obtain ⟨x,y,hx,hy,hh,hd⟩ := link u v hg
    refine ⟨x,y,congrArg q hx,congrArg q hy,hh,?_⟩
    dsimp only [b]
    rw [hd,hx,hy,hc]

/-- An ordinary labelled branch model of a bipartite remainder lifts to an odd
model after restoring a bounded number of deleted vertices. The deleted
vertices are retained as isolated vertices in the remainder. Two subsets
of the finite index set record identity and adjacency to deleted vertices.
The matching bit makes every chosen representative have colour false. -/
lemma bounded_deletion (ordinary : H1) (k : ℕ) (n : ℕ → ℕ)
    (G : ∀ i, SimpleGraph (Fin (n i)))
    (S : ∀ i, Finset (Fin (n i))) (hs : ∀ i, (S i).card ≤ k)
    (b : ∀ i, Fin (n i) → Bool)
    (hb : ∀ i x y, x ∉ S i → y ∉ S i → (G i).Adj x y → b i x ≠ b i y) :
    ∃ i j, i < j ∧ IsOddMinor (G i) (G j) := by
  classical
  let R (i : ℕ) : SimpleGraph (Fin (n i)) := {
    Adj := fun x y ↦ x ∉ S i ∧ y ∉ S i ∧ (G i).Adj x y
    symm := ⟨fun _ _ h ↦ ⟨h.2.1,h.1,h.2.2.symm⟩⟩
    loopless := ⟨fun _ h ↦ h.2.2.ne rfl⟩ }
  let num (i : ℕ) : ↥(S i) ↪ Fin k :=
    (S i).equivFin.toEmbedding.trans (Fin.castLEEmb (hs i))
  let tag (i : ℕ) (x : Fin (n i)) : Set (Fin k) :=
    {a | ∃ v, num i v = a ∧ v.val = x}
  let links (i : ℕ) (x : Fin (n i)) : Set (Fin k) :=
    {a | ∃ v, num i v = a ∧ (G i).Adj v.val x}
  let label (i : ℕ) (x : Fin (n i)) := (b i x,tag i x,links i x)
  obtain ⟨i,j,hij,T,q,reps,conn,edges⟩ :=
    ordinary (Bool × Set (Fin k) × Set (Fin k)) n R label
      (fun i ↦ ⟨b i,fun x y h ↦ hb i x y h.1 h.2.1 h.2.2⟩)
  choose v hv using reps
  have hq (x) : q (v x) = x := (hv x).1
  have bit (x) : b j (v x).val = b i x := congrArg Prod.fst (hv x).2
  have ident (x) : tag j (v x).val = tag i x := congrArg (fun a ↦ a.2.1) (hv x).2
  have nbr (x) : links j (v x).val = links i x := congrArg (fun a ↦ a.2.2) (hv x).2
  have restore (x y) (hx : x ∈ S i) (he : (G i).Adj x y) :
      (G j).Adj (v x).val (v y).val := by
    let a := num i ⟨x,hx⟩
    have ht : a ∈ tag j (v x).val := by rw [ident]; exact ⟨⟨x,hx⟩,rfl,rfl⟩
    have hl : a ∈ links j (v y).val := by rw [nbr]; exact ⟨⟨x,hx⟩,rfl,he⟩
    obtain ⟨z,hz,hxv⟩ := ht
    obtain ⟨w,hw,hyv⟩ := hl
    rw [← hxv, (num j).injective (hz.trans hw.symm)]
    exact hyv
  let c (u : T) := b j u.val ^^ b i (q u)
  have hc (x) : c (v x) = false := by simp [c,hq,bit]
  refine ⟨i,j,hij,odd_of_branches Subtype.val Subtype.val_injective q c
    (fun x ↦ ⟨v x,hq x⟩) ?_ ?_⟩
  · intro P hp
    apply conn
    intro u w he hR hu
    apply hp u w he hR.2.2 _ hu
    dsimp only [c]
    rw [he,Ne,Bool.xor_left_inj]
    exact hb j _ _ hR.1 hR.2.1 hR.2.2
  · intro x y he
    by_cases hx : x ∈ S i
    · exact ⟨v x,v y,hq x,hq y,restore x y hx he,by rw [hc,hc]⟩
    by_cases hy : y ∈ S i
    · exact ⟨v x,v y,hq x,hq y,(restore y x hy he.symm).symm,by rw [hc,hc]⟩
    obtain ⟨u,w,hux,hwy,hR⟩ := edges x y ⟨hx,hy,he⟩
    refine ⟨u,w,hux,hwy,hR.2.2,?_⟩
    have hflip (a b c d : Bool) (h₁ : a ≠ b) (h₂ : c ≠ d) :
        (a ^^ c) = (b ^^ d) := by
      cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction
    dsimp only [c]
    rw [hux,hwy]
    exact hflip _ _ _ _ (hb j _ _ hR.1 hR.2.1 hR.2.2) (hb i _ _ hx hy he)

/-- A minimal bad sequence has a well-quasi-ordered collection of strict
lower-rank predecessors. From a bad sequence of predecessors, splice a tail
at the least index of any of its witnesses. A cross-pair in the splice
would contradict transitivity and badness of the original sequence. -/
lemma minimal_obstruction {α : Type} (R : α → α → Prop) (r : α → ℕ)
    (tr : ∀ a b c, R a b → R b c → R a c)
    (start : ℕ → α) (hbad : ∀ i j, i < j → ¬ R (start i) (start j)) :
    ∃ f : ℕ → α, (∀ i j, i < j → ¬ R (f i) (f j)) ∧
      ∀ g : ℕ → α, (∀ j, ∃ i, r (g j) < r (f i) ∧ R (g j) (f i)) →
        ∃ i j, i < j ∧ R (g i) (g j) := by
  classical
  obtain ⟨f,hf,hm⟩ := Set.PartiallyWellOrderedOn.exists_min_bad_of_exists_bad R r Set.univ
    ⟨start,fun _ ↦ Set.mem_univ _,hbad⟩
  refine ⟨f,hf.2,?_⟩
  intro g hg
  choose w hw using hg
  have hex : ∃ n, ∃ j, w j = n := ⟨w 0,0,rfl⟩
  let m := Nat.find hex
  obtain ⟨k,hk⟩ := Nat.find_spec hex
  have hmin (j) : m ≤ w j := Nat.find_min' hex ⟨j,rfl⟩
  let h (j : ℕ) := if j < m then f j else g (k+(j-m))
  have he (j) (hj : j < m) : f j = h j := by simp [h,hj]
  have hl : r (h m) < r (f m) := by
    have hk' : w k = m := hk
    simpa [h,hk'] using (hw k).1
  by_contra hnone
  apply hm m h he hl
  refine ⟨fun _ ↦ Set.mem_univ _,?_⟩
  intro a b hab
  by_cases ha : a < m
  · rw [← he a ha]
    by_cases hb : b < m
    · rw [← he b hb]
      exact hf.2 a b hab
    · rw [show h b = g (k+(b-m)) by simp [h,hb]]
      intro hcross
      exact hf.2 a _ (ha.trans_le (hmin _)) (tr _ _ _ hcross (hw _).2)
  · have hb : ¬ b < m := by omega
    simp only [h,if_neg ha,if_neg hb]
    exact fun h' ↦ hnone ⟨k+(a-m),k+(b-m),by omega,h'⟩

lemma odd_embedding {A B : Type} {F : SimpleGraph A} {G : SimpleGraph B}
    (e : A → B) (hi : Function.Injective e)
    (he : ∀ x y, F.Adj x y → G.Adj (e x) (e y)) : IsOddMinor F G := by
  apply odd_of_branches e hi id (fun _ ↦ false) Function.surjective_id
  · intro P _ u v h
    exact Eq.mp (congrArg P h)
  · exact fun x y h ↦ ⟨x,y,rfl,rfl,he x y h,rfl⟩

/-- Combine two odd models on disjoint sides of a separation of order zero.
The host need not have an empty cut between its two sides. -/
lemma odd_glue {A B : Type} {F : SimpleGraph A} {G : SimpleGraph B}
    (S : Set A) (T : Set B)
    (sep : ∀ x y, F.Adj x y → (x ∈ S ↔ y ∈ S))
    (hl : IsOddMinor (F.induce S) (G.induce T))
    (hr : IsOddMinor (F.induce Sᶜ) (G.induce Tᶜ)) : IsOddMinor F G := by
  obtain ⟨U,q,c,sq,pq,eq⟩ := branches hl
  obtain ⟨V,r,d,sr,pr,er⟩ := branches hr
  let embed : (↥U ⊕ ↥V) → B := Sum.elim (fun u ↦ u.val.val) (fun v ↦ v.val.val)
  let proj : (↥U ⊕ ↥V) → A := Sum.elim (fun u ↦ (q u).val) (fun v ↦ (r v).val)
  have diff {X : Type} {P : Set X} (u : P) (v : ↥(Pᶜ : Set X)) : u.val ≠ v.val :=
    fun e ↦ v.property (e ▸ u.property)
  have hi : Function.Injective embed := by
    rintro (u|u) (v|v) h
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
    · exact (diff u.val v.val h).elim
    · exact (diff v.val u.val h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext h))
  refine odd_of_branches embed hi proj (Sum.elim c d) ?_ ?_ ?_
  · intro x
    by_cases hx : x ∈ S
    · obtain ⟨u,hu⟩ := sq ⟨x,hx⟩
      exact ⟨Sum.inl u,congrArg Subtype.val hu⟩
    · obtain ⟨u,hu⟩ := sr ⟨x,hx⟩
      exact ⟨Sum.inr u,congrArg Subtype.val hu⟩
  · rintro P hp (u|u) (v|v) huv
    · exact pq (fun z ↦ P (.inl z))
        (fun a b h ↦ hp (.inl a) (.inl b) (congrArg Subtype.val h)) u v (Subtype.ext huv)
    · exact (diff (q u) (r v) huv).elim
    · exact (diff (q v) (r u) huv.symm).elim
    · exact pr (fun z ↦ P (.inr z))
        (fun a b h ↦ hp (.inr a) (.inr b) (congrArg Subtype.val h)) u v (Subtype.ext huv)
  · intro x y h
    by_cases hx : x ∈ S
    · obtain ⟨u,v,hu,hv,ha,hc⟩ := eq ⟨x,hx⟩ ⟨y,(sep x y h).mp hx⟩ h
      exact ⟨.inl u,.inl v,congrArg Subtype.val hu,congrArg Subtype.val hv,ha,hc⟩
    · obtain ⟨u,v,hu,hv,ha,hc⟩ := er ⟨x,hx⟩ ⟨y,mt (sep x y h).mpr hx⟩ h
      exact ⟨.inr u,.inr v,congrArg Subtype.val hu,congrArg Subtype.val hv,ha,hc⟩

lemma code_part {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) (x : Fin n)
    (hx : x ∉ S) :
    ∃ F : (m : ℕ) × SimpleGraph (Fin m), F.1 < n ∧ IsOddMinor F.2 G ∧
      IsOddMinor F.2 (G.induce S) ∧ IsOddMinor (G.induce S) F.2 := by
  classical
  let e := Fintype.equivFin ↥S
  let F := (G.induce S).comap e.symm
  have h : IsOddMinor F (G.induce S) := odd_embedding e.symm e.symm.injective
    (fun _ _ h ↦ h)
  refine ⟨⟨Fintype.card ↥S,F⟩,?_,odd_trans h (odd_embedding Subtype.val
    Subtype.val_injective (fun _ _ h ↦ h)),h,?_⟩
  · simpa using Fintype.card_subtype_lt (p := fun z ↦ z ∈ S) hx
  · apply odd_embedding e e.injective
    intro a b hab
    simpa [F] using hab

/-- Infinitely many disconnected terms would give two sequences of smaller
odd minors. Take an increasing subsequence on the first side of each cut
and one comparable pair on the other side. -/
lemma eventually_preconnected (f : ℕ → (n : ℕ) × SimpleGraph (Fin n))
    (bad : ∀ i j, i < j → ¬ IsOddMinor (f i).2 (f j).2)
    (lower : ∀ g : ℕ → (n : ℕ) × SimpleGraph (Fin n),
      (∀ j, ∃ i, (g j).1 < (f i).1 ∧ IsOddMinor (g j).2 (f i).2) →
      ∃ i j, i < j ∧ IsOddMinor (g i).2 (g j).2) :
    ∃ N : ℕ, ∀ i > N, (f i).2.Preconnected := by
  classical
  by_contra! hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_strictMono_subsequence hn
  let G (i : ℕ) := (f (p i)).2
  have split (i : ℕ) : ∃ x y, ¬ (G i).Reachable x y := by
    by_contra! h
    exact hd i h
  choose x y hxy using split
  let S (i : ℕ) := {u | (G i).Reachable (x i) u}
  have sep (i : ℕ) (a b) (hab : (G i).Adj a b) : a ∈ S i ↔ b ∈ S i :=
    ⟨fun h ↦ SimpleGraph.Reachable.trans h hab.reachable,
     fun h ↦ SimpleGraph.Reachable.trans h hab.symm.reachable⟩
  choose L hL hl hl₁ hl₂ using fun i ↦ code_part (G i) (S i) (y i) (hxy i)
  choose R hR hr hr₁ hr₂ using fun i ↦ code_part (G i) (S i)ᶜ (x i)
    (fun hc ↦ hc (SimpleGraph.Reachable.refl _))
  let rel (A B : (n : ℕ) × SimpleGraph (Fin n)) := IsOddMinor A.2 B.2
  have : IsTrans _ rel := ⟨fun _ _ _ ↦ odd_trans⟩
  obtain ⟨a,ha|ha⟩ := exists_increasing_or_nonincreasing_subseq rel L
  · obtain ⟨i,j,hij,h⟩ := lower (fun i ↦ R (a i)) (fun i ↦ ⟨p (a i),hR _,hr _⟩)
    apply bad _ _ (hp (a.strictMono hij))
    apply odd_glue (S (a i)) (S (a j)) (sep (a i))
    · exact odd_trans (hl₂ _) (odd_trans (ha i j hij) (hl₁ _))
    · exact odd_trans (hr₂ _) (odd_trans h (hr₁ _))
  · obtain ⟨i,j,hij,h⟩ := lower (fun i ↦ L (a i)) (fun i ↦ ⟨p (a i),hL _,hl _⟩)
    exact ha i j hij h

/-- A bad sequence excludes the odd clique on the order of its first term
in every later term. If any fixed deletion budget suffices arbitrarily
late, the bounded-deletion lemma contradicts badness. Otherwise a diagonal
subsequence avoids every prescribed budget in turn. -/
lemma sequence_pair (ordinary : H1) (residual : H2)
    (orig : ℕ → ℕ) (graphs : ∀ i, SimpleGraph (Fin (orig i))) :
    ∃ i j, i < j ∧ IsOddMinor (graphs i) (graphs j) := by
  classical
  by_contra initial
  obtain ⟨g,hbad,lower⟩ := minimal_obstruction
    (α := (n : ℕ) × SimpleGraph (Fin n))
    (fun A B ↦ IsOddMinor A.2 B.2) Sigma.fst (fun _ _ _ ↦ odd_trans)
    (fun i ↦ ⟨orig i,graphs i⟩) (fun i j hij h ↦ initial ⟨i,j,hij,h⟩)
  let n (i : ℕ) := (g i).1
  let G (i : ℕ) := (g i).2
  have bad : ¬ ∃ i j, i < j ∧ IsOddMinor (G i) (G j) := by
    rintro ⟨i,j,hij,h⟩
    exact hbad i j hij h
  obtain ⟨cut,hcut⟩ := eventually_preconnected g hbad lower
  have exclude (i : ℕ) (hi : 0 < i) : ¬ IsOddMinor (⊤ : SimpleGraph (Fin (n 0))) (G i) := by
    intro ht
    exact bad ⟨0,i,hi,odd_mono le_top ht⟩
  let small (k i : ℕ) := ∃ S : Finset (Fin (n i)), S.card ≤ k ∧
    ∃ b : Fin (n i) → Bool, ∀ x y, x ∉ S → y ∉ S → (G i).Adj x y → b x ≠ b y
  have bound (k : ℕ) : ∃ N : ℕ, ∀ i > N, ¬ small k i := by
    by_contra! h
    obtain ⟨f,hf,hs⟩ := Nat.exists_strictMono_subsequence h
    unfold small at hs
    choose S hS b hb using hs
    obtain ⟨i,j,hij,he⟩ := bounded_deletion ordinary k (n ∘ f) (fun i ↦ G (f i)) S hS b hb
    exact bad ⟨f i,f j,hf hij,he⟩
  choose N hN using bound
  let f : ℕ → ℕ := Nat.rec (cut + N (n 0) + 1) (fun _ m ↦ m + N (n m) + 1)
  have hf : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro i
    change f i < f i + N (n (f i)) + 1
    omega
  have hcut' (i : ℕ) : cut < f i := by
    apply lt_of_lt_of_le _ (hf.monotone (Nat.zero_le i))
    change cut < cut + N (n 0) + 1
    omega
  let budget (i : ℕ) := if i = 0 then n 0 else n (f (i-1))
  have hg (i : ℕ) : N (budget i) < f i := by
    cases i with
    | zero =>
      change N (n 0) < cut + N (n 0) + 1
      omega
    | succ i =>
      have e : budget (i+1) = n (f i) := by simp [budget]
      rw [e]
      change N (n (f i)) < f i + N (n (f i)) + 1
      omega
  have hard (i : ℕ) (S : Finset (Fin (n (f i)))) (hS : S.card ≤ budget i)
      (b : Fin (n (f i)) → Bool) :
      ∃ x y, x ∉ S ∧ y ∉ S ∧ (G (f i)).Adj x y ∧ b x = b y := by
    by_contra! h
    exact hN (budget i) (f i) (hg i) ⟨S,hS,b,h⟩
  have conn (i : ℕ) : (G (f i)).Connected := by
    obtain ⟨x,_⟩ := hard i ∅ (by simp) (fun _ ↦ false)
    have : Nonempty (Fin (n (f i))) := ⟨x⟩
    exact ⟨hcut (f i) (hcut' i)⟩
  obtain ⟨i,j,hij,he⟩ := residual (n 0) (n ∘ f) (fun i ↦ G (f i))
    (fun i ↦ exclude (f i) (Nat.zero_lt_of_lt (hg i))) conn
    (fun w hw ↦ lower w (fun j ↦ by
      obtain ⟨i,h₁,h₂⟩ := hw j
      exact ⟨f i,h₁,h₂⟩)) hard
  exact bad ⟨f i,f j,hf hij,he⟩

/-- The sequence property gives a finite dominating subfamily. This step
does not need transitivity or a decidable test for the relation. -/
lemma finite_dominating {α : Type} (R : α → α → Prop)
    (good : ∀ f : ℕ → α, ∃ i j, i < j ∧ R (f i) (f j)) (D : Set α) :
    ∃ s : Finset α, (↑s : Set α) ⊆ D ∧ ∀ x ∈ D, ∃ y ∈ s, R y x := by
  classical
  by_contra bad
  let T := {s : Finset α // (↑s : Set α) ⊆ D}
  have pick (s : T) : ∃ x ∈ D, ∀ y ∈ s.val, ¬ R y x := by
    by_contra! hn
    exact bad ⟨s.val,s.property,hn⟩
  choose x hx hr using pick
  let step (s : T) : T := ⟨insert (x s) s.val,by
    intro a ha
    rcases Finset.mem_insert.mp ha with h|h
    · exact h.symm ▸ hx s
    · exact s.property h⟩
  let a : ℕ → T := Nat.rec ⟨∅,by simp⟩ (fun _ s ↦ step s)
  have hmem (i j : ℕ) (hij : i < j) : x (a i) ∈ (a j).val := by
    induction j, hij using Nat.le_induction with
    | base => exact Finset.mem_insert_self _ _
    | succ j _ ih => exact Finset.mem_insert_of_mem ih
  obtain ⟨i,j,hij,h⟩ := good (fun i ↦ x (a i))
  exact hr (a j) (x (a i)) (hmem i j hij) h

theorem main : H1 → H2 → type_of% @OMA.S_mo_278287.main := by
  intro ordinary residual D
  obtain ⟨s,hs,hdom⟩ := finite_dominating
    (α := (n : ℕ) × SimpleGraph (Fin n)) (fun A B ↦ IsOddMinor A.2 B.2)
    (fun f ↦ sequence_pair ordinary residual (fun i ↦ (f i).1) (fun i ↦ (f i).2)) D
  refine ⟨s,hs,fun m G ↦ ⟨fun h F hF ↦ h F (hs hF),?_⟩⟩
  intro h F hF hFG
  obtain ⟨Y,hY,hYF⟩ := hdom F hF
  exact h Y hY (odd_trans hYF hFG)

end OMA.R_mo_278287_R2


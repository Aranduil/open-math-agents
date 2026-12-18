import OMAStatements.S_mo_228261

open Set
namespace TransProof
variable {X I : Type} [TopologicalSpace X] [Nonempty X] [LinearOrder I]

abbrev Cap {J X : Type} (p : J → Set X) (s : Finset J) : Set X := ⋂ j ∈ s, p j

def ExtendAt (i : I) (p : Iio i → Set X) (w : Set X) := ∀ s : Finset (Iio i), (w ∩ Cap p s).Nonempty

lemma assembled (W : I → Set X) (s : Finset I) (h : ∀ i ∈ s, ExtendAt i (fun j => W j.1) (W i)) : (Cap W s).Nonempty := by
  classical
  by_cases hs : s.Nonempty
  · let i := s.max' hs
    obtain ⟨x,hxi,hx⟩ := h i (Finset.max'_mem s hs) (s.subtype (· < i))
    refine ⟨x, mem_iInter₂.mpr fun j hj => ?_⟩
    rcases lt_or_eq_of_le (Finset.le_max' s j hj : j ≤ i) with hji | he
    · exact mem_iInter₂.mp hx ⟨j,hji⟩ (Finset.mem_subtype.mpr hj)
    · exact he.symm ▸ hxi
  · simp [Cap, Finset.not_nonempty_iff_eq_empty.mp hs]

lemma recursively_refine [WellFoundedLT I] (D : I → Set X)
    (step : ∀ (i : I) (p : Iio i → Set X), (∀ j, IsOpen (p j)) → (∀ s, (Cap p s).Nonempty) →
      ∃ w : Set X, IsOpen w ∧ closure w ⊆ D i ∧ ExtendAt i p w) :
    ∃ W : I → Set X, (∀ i, closure (W i) ⊆ D i) ∧ ∀ s, (Cap W s).Nonempty := by
  classical
  let chooseW (i : I) (p : Iio i → Set X) : Set X := if h : ∃ w : Set X, IsOpen w ∧ closure w ⊆ D i ∧ ExtendAt i p w then h.choose else univ
  let W : I → Set X := wellFounded_lt.fix fun i rec => chooseW i (fun j => rec j.1 j.2)
  have eqn (i : I) : W i = chooseW i (fun j => W j.1) := WellFounded.fix_eq _ _ _
  have good (i : I) : IsOpen (W i) ∧ closure (W i) ⊆ D i ∧ ExtendAt i (fun j => W j.1) (W i) := by
    apply (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).induction i
    intro i ih
    have he := step i (fun j => W j.1) (fun j => (ih j.1 j.2).1) (by
      intro s
      have hh := assembled W (s.image Subtype.val) (by
        intro j hj
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
        exact (ih a.1 a.2).2.2)
      obtain ⟨x,hx⟩ := hh
      exact ⟨x,mem_iInter₂.mpr fun j hj => mem_iInter₂.mp hx j.1 (Finset.mem_image_of_mem _ hj)⟩)
    simpa only [eqn i, chooseW, dif_pos he] using he.choose_spec
  exact ⟨W,fun i => (good i).2.1,fun s => assembled W s fun i _ => (good i).2.2⟩

lemma card_ind (P : Type → Prop) (hc : ∀ (I : Type) [Countable I], P I)
    (hs : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I], (∀ i : I, P (Finset (Iio i))) → P I) (I : Type) : P I := by
  have main (c : Cardinal.{0}) : ∀ (J : Type), Cardinal.mk J = c → P J := by
    apply (wellFounded_lt : WellFounded ((· < ·) : Cardinal.{0} → Cardinal.{0} → Prop)).induction c
    intro c ih J e
    subst c
    obtain ⟨lo,wf,heq⟩ := Cardinal.exists_ord_eq_type_lt J
    apply hs J
    intro i
    by_cases hh : Countable (Iio i)
    · exact hc _
    · have : Infinite (Iio i) := not_finite_iff_infinite.mp (fun h => hh inferInstance)
      apply ih _ _ _ rfl
      rw [Cardinal.mk_finset_of_infinite]
      exact Cardinal.mk_Iio_lt i heq
  exact main _ I rfl

lemma filterstep {X J : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (D L : Set X) (ho : IsOpen D) (hL : IsClosed L) (hsub : L ⊆ D)
    (p : J → Set X) (h : ∀ s, (L ∩ Cap p s).Nonempty) :
    ∃ w : Set X, IsOpen w ∧ closure w ⊆ D ∧ ∀ s, (w ∩ Cap p s).Nonempty := by
  classical
  obtain ⟨y,hyL,hyall⟩ := hL.isCompact.inter_iInter_nonempty (fun s : Finset J => closure (Cap p s)) (fun _ => isClosed_closure) (by
    intro e
    obtain ⟨x,hxL,hx⟩ := h (e.biUnion id)
    refine ⟨x,hxL,mem_iInter₂.mpr fun s hs => subset_closure (mem_iInter₂.mpr fun j hj => ?_)⟩
    exact mem_iInter₂.mp hx j (Finset.mem_biUnion.mpr ⟨s,hs,hj⟩))
  obtain ⟨w,hw,hym,hc⟩ := normal_exists_closure_subset (isClosed_singleton (x := y)) ho (singleton_subset_iff.mpr (hsub hyL))
  exact ⟨w,hw,hc,fun s => mem_closure_iff.mp (mem_iInter.mp hyall s) w hw (singleton_subset_iff.mp hym)⟩

variable {T : Type} [Group T] [MulAction T X]

def sat (T : Type) [Group T] {X : Type} [MulAction T X] (U : Set X) := ⋃ t : T, (fun x : X => t • x) ⁻¹' U

def Good (T X I : Type) [Group T] [TopologicalSpace X] [MulAction T X] :=
  ∀ U : I → Set X, (∀ i, IsOpen (U i)) → (∀ i,(U i).Nonempty) → ∃ x : X, ∀ i, x ∈ sat T (U i)

lemma stepData {J : Type} [CompactSpace X] [T2Space X] (hgood : Good T X (Finset J))
    (hc : ∀ t : T, Continuous fun x : X => t • x)
    (hm : ∀ x y : X, y ∈ closure (MulAction.orbit T x) → closure (MulAction.orbit T y) = closure (MulAction.orbit T x))
    (U : Set X) (hu : IsOpen U) (hun : U.Nonempty) (p : J → Set X) (hop : ∀ j, IsOpen (p j)) (hne : ∀ s, (Cap p s).Nonempty) :
    ∃ w : Set X, IsOpen w ∧ closure w ⊆ sat T U ∧ ∀ s, (w ∩ Cap p s).Nonempty := by
  classical
  let A (s : Finset J) := if s = ∅ then U else Cap p s
  obtain ⟨x,hx⟩ := hgood A (fun s => by dsimp [A]; split <;> first | exact hu | exact isOpen_biInter_finset fun j _ => hop j) (fun s => by dsimp [A]; split <;> first | exact hun | exact hne s)
  have hxU : x ∈ sat T U := by simpa [A] using hx ∅
  obtain ⟨t,ht⟩ := mem_iUnion.mp hxU
  apply filterstep (sat T U) (closure (MulAction.orbit T x)) (isOpen_iUnion fun g => hu.preimage (hc g)) isClosed_closure
  · intro y hy
    have hh : t • x ∈ closure (MulAction.orbit T y) := (hm x y hy).symm ▸ subset_closure (MulAction.mem_orbit x t)
    obtain ⟨_,hz,g,rfl⟩ := mem_closure_iff.mp hh U hu ht
    exact mem_iUnion.mpr ⟨g,hz⟩
  · intro s
    by_cases hs : s = ∅
    · subst s
      exact ⟨x,subset_closure (MulAction.mem_orbit_self x),by simp [Cap]⟩
    · have hh : x ∈ sat T (Cap p s) := by simpa [A,hs] using hx s
      obtain ⟨g,hg⟩ := mem_iUnion.mp hh
      exact ⟨g • x,subset_closure (MulAction.mem_orbit x g),hg⟩

end TransProof

open TransProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228261.main) := by
  classical
  rintro ⟨T,gt,X,tx,cx,hx,ne,act,hc,ht,hm,z,hn⟩
  have allGood : ∀ I : Type, Good T X I := by
    apply card_ind
    · intro I inst U ho he
      have hd : Dense (⋂ i, sat T (U i)) := by
        apply dense_iInter_of_isOpen
        · exact fun i => isOpen_iUnion fun t => (ho i).preimage (hc t)
        · intro i
          rw [dense_iff_inter_open]
          intro V hv hne
          obtain ⟨t,y,⟨x,hxV,rfl⟩,hxU⟩ := ht V (U i) hv (ho i) hne (he i)
          exact ⟨x,hxV,mem_iUnion.mpr ⟨t,hxU⟩⟩
      obtain ⟨x,hx⟩ := hd.nonempty
      exact ⟨x,mem_iInter.mp hx⟩
    · intro I lo wf ih U hU hne
      obtain ⟨W,hW,hfin⟩ := recursively_refine (fun i => sat T (U i)) (fun i p => stepData (ih i) hc hm (U i) (hU i) (hne i) p)
      obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty (fun i => isClosed_closure (s := W i)) (by
        intro s
        obtain ⟨x,hx⟩ := hfin s
        exact ⟨x,mem_iInter₂.mpr fun i hi => subset_closure (mem_iInter₂.mp hx i hi)⟩)
      exact ⟨x,fun i => hW i (mem_iInter.mp hx i)⟩
  obtain ⟨x,hxall⟩ := allGood {U : Set X // IsOpen U ∧ U.Nonempty} Subtype.val (fun i => i.2.1) (fun i => i.2.2)
  have hd : Dense (MulAction.orbit T x) := by
    rw [dense_iff_inter_open]
    intro U ho he
    obtain ⟨t,htx⟩ := mem_iUnion.mp (hxall ⟨U,ho,he⟩)
    exact ⟨t • x,htx,MulAction.mem_orbit x t⟩
  exact hn ((hm x z (hd z)).trans hd.closure_eq)
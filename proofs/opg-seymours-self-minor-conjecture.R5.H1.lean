import OMAReductions.R_opg_seymours_self_minor_conjecture_R5
namespace SeymourFinite

/-- Finite partial assignments of finite choices suffice for pair constraints,
without any compatibility assumption between the assignments. -/
theorem pair_compact {V : Type} (A : V → Type) [∀ v, Finite (A v)]
    (R : ∀ u v, A u → A v → Prop)
    (h : ∀ s : Finset V, ∃ f : ∀ v : s, A v, ∀ u v : s, R u v (f u) (f v)) :
    ∃ f : ∀ v, A v, ∀ u v, R u v (f u) (f v) := by
  classical
  letI (v : V) : TopologicalSpace (A v) := ⊥
  letI (v : V) : DiscreteTopology (A v) := ⟨rfl⟩
  have inh (v : V) : Nonempty (A v) := by
    obtain ⟨f,_⟩ := h {v}; exact ⟨f ⟨v,by simp⟩⟩
  let C (i : V × V) : Set (∀ v, A v) := {f | R i.1 i.2 (f i.1) (f i.2)}
  have closed (i : V × V) : IsClosed (C i) := by
    let S : Set (A i.1 × A i.2) := {p | R i.1 i.2 p.1 p.2}
    exact (isClosed_discrete S).preimage ((continuous_apply i.1).prodMk (continuous_apply i.2))
  have fip (s : Finset (V × V)) : (⋂ i ∈ s, C i).Nonempty := by
    let t := s.image Prod.fst ∪ s.image Prod.snd
    obtain ⟨g,hg⟩ := h t
    let f (v : V) : A v := if hv : v ∈ t then g ⟨v,hv⟩ else (inh v).some
    refine ⟨f,Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    have h1 : i.1 ∈ t := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    have h2 : i.2 ∈ t := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    simpa only [C,Set.mem_setOf_eq,f,dif_pos h1,dif_pos h2] using hg ⟨_,h1⟩ ⟨_,h2⟩
  obtain ⟨f,hf⟩ := CompactSpace.iInter_nonempty closed fip
  exact ⟨f,fun u v => Set.mem_iInter.mp hf (u,v)⟩

end SeymourFinite
namespace SeymourFinite

open OMA.S_opg_seymours_self_minor_conjecture

theorem limit_model {V : Type} (G : SimpleGraph V) (S : V → ℕ → Set V) (e : V → ℕ)
    (hconnected : ∀ v i, (G.induce (S v i)).Connected)
    (hmonotone : ∀ v, Monotone (S v))
    (hdisjoint : ∀ i, Pairwise fun u v => Disjoint (S u i) (S v i))
    (hedge : ∀ u v, G.Adj u v → ∃ x ∈ S u (max (e u) (e v)),
      ∃ y ∈ S v (max (e u) (e v)), G.Adj x y) :
    IsSelfMinorModel G (fun v => ⋃ i, S v i) := by
  have stage_subset (v : V) (i : ℕ) : S v i ⊆ ⋃ j, S v j :=
    fun _ hx => Set.mem_iUnion_of_mem i hx
  refine ⟨?_, ?_, ?_⟩
  · intro v
    refine { preconnected := ?_
             nonempty := (hconnected v 0).nonempty.map (Set.inclusion (stage_subset v 0)) }
    intro x y
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp x.property
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp y.property
    exact ((hconnected v (max i j))
      ⟨x.val, hmonotone v (le_max_left i j) hi⟩
      ⟨y.val, hmonotone v (le_max_right i j) hj⟩).map
      (G.induceHomOfLE (stage_subset v (max i j))).toHom
  · intro u v huv
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (hdisjoint (max i j) huv)
      (hmonotone u (le_max_left i j) hi) (hmonotone v (le_max_right i j) hj)
  · intro u v huv
    obtain ⟨x, hx, y, hy, hxy⟩ := hedge u v huv
    exact ⟨x, stage_subset u _ hx, y, stage_subset v _ hy, hxy⟩

end SeymourFinite
namespace SeymourFinite
open OMA.R_opg_seymours_self_minor_conjecture_R5 OMA.S_opg_seymours_self_minor_conjecture

theorem of_tables : H1 := by
  classical
  intro V G e h
  let Compatible (a b : V × ℕ) (s t : Finset V) : Prop :=
    (a.1 = b.1 → a.2 ≤ b.2 → s ⊆ t) ∧
      (a.1 ≠ b.1 → a.2 = b.2 → Disjoint s t) ∧
      (G.Adj a.1 b.1 → a.2 = max (e a.1) (e b.1) → b.2 = a.2 →
        ∃ x ∈ s, ∃ y ∈ t, G.Adj x y)
  obtain ⟨M,hm,hconn,hF⟩ := h
  let A (a : V × ℕ) := ↥(M a)
  have hlocal (F : Finset (V × ℕ)) : ∃ f : ∀ a : F, A a,
      ∀ a b : F, Compatible a b (f a).val (f b).val := by
    obtain ⟨f,hf,hr⟩ := hF F
    exact ⟨fun a => ⟨f a,hf a⟩,hr⟩
  obtain ⟨f,hf⟩ := pair_compact A (fun a b s t => Compatible a b s.val t.val) hlocal
  let S (v : V) (i : ℕ) : Set V := (f (v,i)).val
  have hmono (v : V) : Monotone (S v) := fun i j hij => (hf (v,i) (v,j)).1 rfl hij
  have hd (i : ℕ) : Pairwise fun u v => Disjoint (S u i) (S v i) := by
    intro u v huv
    exact Finset.disjoint_coe.mpr ((hf (u,i) (v,i)).2.1 huv rfl)
  have he (u v : V) (huv : G.Adj u v) := (hf (u,max (e u) (e v)) (v,max (e u) (e v))).2.2 huv rfl rfl
  refine ⟨fun v => ⋃ i, S v i,limit_model G S e (fun v i => hconn _ _ (f (v,i)).property) hmono hd he,?_⟩
  rcases hm with ⟨w,hw⟩ | ⟨⟨v,i⟩,hv⟩ | ⟨u,v,x,y,i,j,huv,hna,hxy,hx,hy⟩
  · exact Or.inl ⟨w,fun v h => by obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h; exact hw (v,i) _ (f _).property hi⟩
  · exact Or.inr (Or.inl ⟨v,(hv _ (f _).property).mono (Set.subset_iUnion (S v) i)⟩)
  · exact Or.inr (Or.inr ⟨u,v,x,y,huv,hna,Set.mem_iUnion.mpr ⟨i,hx _ (f _).property⟩,
      Set.mem_iUnion.mpr ⟨j,hy _ (f _).property⟩,hxy⟩)

end SeymourFinite
theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R5.H1 := SeymourFinite.of_tables

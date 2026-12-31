import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Adapted to Lean 4.33.1 from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Circle
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.WithBot
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Path
theorem SimpleGraph.ncard_neighborSet {V : Type} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.neighborSet v).ncard = G.degree v :=
  (Set.fintypeCard_eq_ncard _).symm.trans (G.card_neighborSet_eq_degree v)
section
namespace GraphMinor
variable {α β : Type}
structure Hypergraph (α β : Type) where
  vertexSet : Set α
  edgeSet : Set β
  Inc : β → α → Prop
  vertex_mem_of_inc : ∀ ⦃e : β⦄ ⦃v : α⦄, Inc e v → v ∈ vertexSet
  edge_mem_of_inc : ∀ ⦃e : β⦄ ⦃v : α⦄, Inc e v → e ∈ edgeSet
  vertexSet_finite : vertexSet.Finite
  edgeSet_finite : edgeSet.Finite
theorem Hypergraph.ext {G H : Hypergraph α β} (hv : G.vertexSet = H.vertexSet)
    (he : G.edgeSet = H.edgeSet) (hi : G.Inc = H.Inc) : G = H := by
  cases G; cases H; congr
namespace Hypergraph
def ends (G : Hypergraph α β) (e : β) : Set α := {v | G.Inc e v}
structure IsSubhypergraph (H G : Hypergraph α β) : Prop where
  vertexSet_subset : H.vertexSet ⊆ G.vertexSet
  edgeSet_subset : H.edgeSet ⊆ G.edgeSet
  ends_eq : ∀ e ∈ H.edgeSet, G.ends e = H.ends e
instance : PartialOrder (Hypergraph α β) where
  le H G := IsSubhypergraph H G
  le_refl G := ⟨subset_rfl, subset_rfl, fun _ _ ↦ rfl⟩
  le_trans G₁ G₂ G₃ h₁₂ h₂₃ :=
    ⟨h₁₂.vertexSet_subset.trans h₂₃.vertexSet_subset,
      h₁₂.edgeSet_subset.trans h₂₃.edgeSet_subset,
      fun e he ↦ (h₂₃.ends_eq e (h₁₂.edgeSet_subset he)).trans (h₁₂.ends_eq e he)⟩
  le_antisymm G H hGH hHG := by
    have hE : G.edgeSet = H.edgeSet := hGH.edgeSet_subset.antisymm hHG.edgeSet_subset
    refine Hypergraph.ext (hGH.vertexSet_subset.antisymm hHG.vertexSet_subset) hE ?_
    funext e v
    apply propext
    by_cases he : e ∈ G.edgeSet
    · have h := congrArg (v ∈ ·) (hGH.ends_eq e he)
      exact h.to_iff.symm
    · constructor
      · intro h
        exact absurd (G.edge_mem_of_inc h) he
      · intro h
        exact absurd (hE ▸ H.edge_mem_of_inc h) he
instance : Union (Hypergraph α β) where
  union G₁ G₂ :=
    { vertexSet := G₁.vertexSet ∪ G₂.vertexSet
      edgeSet := G₁.edgeSet ∪ G₂.edgeSet
      Inc := fun e v ↦ G₁.Inc e v ∨ G₂.Inc e v
      vertex_mem_of_inc := fun _ _ h ↦
        h.elim (fun h ↦ Or.inl (G₁.vertex_mem_of_inc h)) (fun h ↦ Or.inr (G₂.vertex_mem_of_inc h))
      edge_mem_of_inc := fun _ _ h ↦
        h.elim (fun h ↦ Or.inl (G₁.edge_mem_of_inc h)) (fun h ↦ Or.inr (G₂.edge_mem_of_inc h))
      vertexSet_finite := G₁.vertexSet_finite.union G₂.vertexSet_finite
      edgeSet_finite := G₁.edgeSet_finite.union G₂.edgeSet_finite }
instance : Inter (Hypergraph α β) where
  inter G₁ G₂ :=
    { vertexSet := G₁.vertexSet ∩ G₂.vertexSet
      edgeSet := G₁.edgeSet ∩ G₂.edgeSet
      Inc := fun e v ↦ G₁.Inc e v ∧ G₂.Inc e v
      vertex_mem_of_inc := fun _ _ h ↦ ⟨G₁.vertex_mem_of_inc h.1, G₂.vertex_mem_of_inc h.2⟩
      edge_mem_of_inc := fun _ _ h ↦ ⟨G₁.edge_mem_of_inc h.1, G₂.edge_mem_of_inc h.2⟩
      vertexSet_finite := G₁.vertexSet_finite.subset Set.inter_subset_left
      edgeSet_finite := G₁.edgeSet_finite.subset Set.inter_subset_left }
def biUnion {ι : Type} (s : Finset ι) (G : ι → Hypergraph α β) : Hypergraph α β where
  vertexSet := ⋃ i ∈ s, (G i).vertexSet
  edgeSet := ⋃ i ∈ s, (G i).edgeSet
  Inc e v := ∃ i ∈ s, (G i).Inc e v
  vertex_mem_of_inc _ _ h := by
    obtain ⟨i, hi, h⟩ := h
    exact Set.mem_biUnion hi ((G i).vertex_mem_of_inc h)
  edge_mem_of_inc _ _ h := by
    obtain ⟨i, hi, h⟩ := h
    exact Set.mem_biUnion hi ((G i).edge_mem_of_inc h)
  vertexSet_finite := Set.Finite.biUnion s.finite_toSet fun i _ ↦ (G i).vertexSet_finite
  edgeSet_finite := Set.Finite.biUnion s.finite_toSet fun i _ ↦ (G i).edgeSet_finite
def deleteEdges (G : Hypergraph α β) (F : Set β) : Hypergraph α β where
  vertexSet := G.vertexSet
  edgeSet := G.edgeSet \ F
  Inc e v := G.Inc e v ∧ e ∉ F
  vertex_mem_of_inc _ _ h := G.vertex_mem_of_inc h.1
  edge_mem_of_inc _ _ h := ⟨G.edge_mem_of_inc h.1, h.2⟩
  vertexSet_finite := G.vertexSet_finite
  edgeSet_finite := G.edgeSet_finite.subset Set.sdiff_subset
structure IsSeparation (G G₁ G₂ : Hypergraph α β) : Prop where
  left_le : G₁ ≤ G
  right_le : G₂ ≤ G
  union_eq : G₁ ∪ G₂ = G
  edgeSet_inter_eq : (G₁ ∩ G₂).edgeSet = ∅
noncomputable def separationOrder (G₁ G₂ : Hypergraph α β) : ℕ := (G₁ ∩ G₂).vertexSet.ncard
end Hypergraph
namespace RootedHypergraph
end RootedHypergraph
end GraphMinor
end
section
namespace GraphMinor
namespace Hypergraph
variable {α β : Type}
def deleteVertices (G : Hypergraph α β) (X : Set α) : Hypergraph α β where
  vertexSet := G.vertexSet \ X
  edgeSet := {e ∈ G.edgeSet | ∀ v ∈ X, ¬ G.Inc e v}
  Inc e v := G.Inc e v ∧ ∀ w ∈ X, ¬ G.Inc e w
  vertex_mem_of_inc _ _ h := ⟨G.vertex_mem_of_inc h.1, fun hv ↦ h.2 _ hv h.1⟩
  edge_mem_of_inc _ _ h := ⟨G.edge_mem_of_inc h.1, h.2⟩
  vertexSet_finite := G.vertexSet_finite.subset Set.sdiff_subset
  edgeSet_finite := G.edgeSet_finite.subset fun _ h ↦ h.1
instance : Bot (Hypergraph α β) where
  bot :=
    { vertexSet := ∅
      edgeSet := ∅
      Inc := fun _ _ ↦ False
      vertex_mem_of_inc := fun _ _ h ↦ h.elim
      edge_mem_of_inc := fun _ _ h ↦ h.elim
      vertexSet_finite := Set.finite_empty
      edgeSet_finite := Set.finite_empty }
instance : OrderBot (Hypergraph α β) where
  bot_le _ := ⟨Set.empty_subset _, Set.empty_subset _, fun _ h ↦ h.elim⟩
end Hypergraph
namespace GM10
open SimpleGraph Hypergraph
variable {α β ι ι' : Type}
def TangleAxiom1 (G : Hypergraph α β) (θ : ℕ)
    (𝒯 : Set (Hypergraph α β × Hypergraph α β)) : Prop :=
  ∀ ⦃A B : Hypergraph α β⦄, G.IsSeparation A B → separationOrder A B < θ →
    (A, B) ∈ 𝒯 ∨ (B, A) ∈ 𝒯
def TangleAxiom2 (G : Hypergraph α β) (𝒯 : Set (Hypergraph α β × Hypergraph α β)) : Prop :=
  ∀ ⦃A₁ B₁ A₂ B₂ A₃ B₃ : Hypergraph α β⦄,
    (A₁, B₁) ∈ 𝒯 → (A₂, B₂) ∈ 𝒯 → (A₃, B₃) ∈ 𝒯 → A₁ ∪ A₂ ∪ A₃ ≠ G
def TangleAxiom3 (G : Hypergraph α β) (𝒯 : Set (Hypergraph α β × Hypergraph α β)) : Prop :=
  ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → A.vertexSet ≠ G.vertexSet
structure IsTangle (G : Hypergraph α β) (θ : ℕ)
    (𝒯 : Set (Hypergraph α β × Hypergraph α β)) : Prop where
  one_le : 1 ≤ θ
  isSeparation : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → G.IsSeparation A B
  order_lt : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → separationOrder A B < θ
  axiom1 : TangleAxiom1 G θ 𝒯
  axiom2 : TangleAxiom2 G 𝒯
  axiom3 : TangleAxiom3 G 𝒯
noncomputable def tangleNumber (G : Hypergraph α β) : ℕ :=
  sSup {θ : ℕ | ∃ 𝒯, IsTangle G θ 𝒯}
def truncation (𝒯 : Set (Hypergraph α β × Hypergraph α β)) (θ' : ℕ) :
    Set (Hypergraph α β × Hypergraph α β) :=
  {p ∈ 𝒯 | separationOrder p.1 p.2 < θ'}
noncomputable def edgeSize (G : Hypergraph α β) (e : β) : ℕ :=
  (G.ends e).ncard
def edgeHypergraph (G : Hypergraph α β) (e : β) : Hypergraph α β where
  vertexSet := G.ends e
  edgeSet := {e}
  Inc e' v := e' = e ∧ G.Inc e v
  vertex_mem_of_inc _ _ h := h.2
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := G.vertexSet_finite.subset fun _ h ↦ G.vertex_mem_of_inc h
  edgeSet_finite := Set.finite_singleton e
def vertexHypergraph (v : α) : Hypergraph α β where
  vertexSet := {v}
  edgeSet := ∅
  Inc _ _ := False
  vertex_mem_of_inc _ _ h := h.elim
  edge_mem_of_inc _ _ h := h.elim
  vertexSet_finite := Set.finite_singleton v
  edgeSet_finite := Set.finite_empty
def IsExtreme (𝒯 : Set (Hypergraph α β × Hypergraph α β)) (A B : Hypergraph α β) : Prop :=
  (A, B) ∈ 𝒯 ∧ ∀ ⦃A' B' : Hypergraph α β⦄, (A', B') ∈ 𝒯 → A ≤ A' → B' ≤ B → A' = A ∧ B' = B
structure IsConnectivityFunction (E : Set β) (κ : Set β → ℤ) : Prop where
  compl_eq : ∀ ⦃X : Set β⦄, X ⊆ E → κ X = κ (E \ X)
  submodular : ∀ ⦃X Y : Set β⦄, X ⊆ E → Y ⊆ E → κ (X ∪ Y) + κ (X ∩ Y) ≤ κ X + κ Y
def IsEfficient (E : Set β) (κ : Set β → ℤ) (X : Set β) : Prop :=
  X ⊆ E ∧ κ X ≤ 0
structure IsBias (E : Set β) (κ : Set β → ℤ) (ℬ : Set (Set β)) : Prop where
  isEfficient : ∀ ⦃X : Set β⦄, X ∈ ℬ → IsEfficient E κ X
  mem_or_compl_mem : ∀ ⦃X : Set β⦄, IsEfficient E κ X → X ∈ ℬ ∨ E \ X ∈ ℬ
  union_ne : ∀ ⦃X Y Z : Set β⦄, X ∈ ℬ → Y ∈ ℬ → Z ∈ ℬ → X ∪ Y ∪ Z ≠ E
def BiasExtends (E : Set β) (κ : Set β → ℤ) (𝒜 ℬ : Set (Set β)) : Prop :=
  IsBias E κ ℬ ∧ 𝒜 ⊆ ℬ
open Classical in
def IsLeaf [Fintype ι] (T : SimpleGraph ι) (v : ι) : Prop :=
  T.degree v ≤ 1
def leafSet [Fintype ι] (T : SimpleGraph ι) : Set ι :=
  {v | IsLeaf T v}
open Classical in
structure IsTernaryTree [Fintype ι] (T : SimpleGraph ι) : Prop where
  isTree : T.IsTree
  degree_eq_one_or_three : ∀ v : ι, T.degree v = 1 ∨ T.degree v = 3
def IsTreeIncidence (T : SimpleGraph ι) (v : ι) (e : Sym2 ι) : Prop :=
  e ∈ T.incidenceSet v
open Classical in
structure IsTreeLabelling [Fintype ι] (E : Set β) (κ : Set β → ℤ) (𝒜 : Set (Set β))
    (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β) : Prop where
  isTernaryTree : IsTernaryTree T
  isEfficient : ∀ ⦃v : ι⦄ ⦃e : Sym2 ι⦄, IsTreeIncidence T v e → IsEfficient E κ (α v e)
  compl_eq : ∀ ⦃u v : ι⦄, T.Adj u v → α u s(u, v) = E \ α v s(u, v)
  leaf_eq_or_union_eq : ∀ ⦃v : ι⦄ ⦃e : Sym2 ι⦄, IsTreeIncidence T v e → IsLeaf T v →
    α v e = E ∨ ∃ X ∈ 𝒜, α v e ∪ X = E
  degree_three_union_eq : ∀ ⦃v : ι⦄ ⦃e₁ e₂ e₃ : Sym2 ι⦄,
    IsTreeIncidence T v e₁ → IsTreeIncidence T v e₂ → IsTreeIncidence T v e₃ →
    e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ → α v e₁ ∪ α v e₂ ∪ α v e₃ = E
def IsPassiveIncidence (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β) (ℬ : Set (Set β))
    (v : ι) (e : Sym2 ι) : Prop :=
  IsTreeIncidence T v e ∧ α v e ∉ ℬ
def IsFork (T : SimpleGraph ι) (t : ι) (e₁ e₂ : Sym2 ι) : Prop :=
  IsTreeIncidence T t e₁ ∧ IsTreeIncidence T t e₂ ∧ e₁ ≠ e₂
def IsExactFork (α : ι → Sym2 ι → Set β) (t : ι) (e₁ e₂ : Sym2 ι) : Prop :=
  α t e₁ ∩ α t e₂ = ∅
structure IsExactTreeLabelling [Fintype ι] (E : Set β) (κ : Set β → ℤ) (𝒜 : Set (Set β))
    (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β) : Prop where
  isTreeLabelling : IsTreeLabelling E κ 𝒜 T α
  isExactFork : ∀ ⦃t : ι⦄ ⦃e₁ e₂ : Sym2 ι⦄, IsFork T t e₁ e₂ → IsExactFork α t e₁ e₂
structure IsBranchDecomposition [Fintype ι] (G : Hypergraph α β) (T : SimpleGraph ι)
    (τ : ι → β) : Prop where
  isTernaryTree : IsTernaryTree T
  bijOn : Set.BijOn τ (leafSet T) G.edgeSet
noncomputable def branchEdgeOrder [Fintype ι] (G : Hypergraph α β) (T : SimpleGraph ι)
    (τ : ι → β) (e : Sym2 ι) : ℕ :=
  {v ∈ G.vertexSet | ∃ t₁ ∈ leafSet T, ∃ t₂ ∈ leafSet T,
    ¬ (T.deleteEdges {e}).Reachable t₁ t₂ ∧ G.Inc (τ t₁) v ∧ G.Inc (τ t₂) v}.ncard
noncomputable def branchDecompWidth [Fintype ι] (G : Hypergraph α β) (T : SimpleGraph ι)
    (τ : ι → β) : ℕ :=
  sSup (branchEdgeOrder G T τ '' T.edgeSet)
noncomputable def branchWidth (G : Hypergraph α β) : ℕ :=
  sInf {w : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → β),
    IsBranchDecomposition G T τ ∧ branchDecompWidth G T τ = w}
noncomputable def maxEdgeSize (G : Hypergraph α β) : ℕ :=
  sSup (edgeSize G '' G.edgeSet)
def OnTreePath (T : SimpleGraph ι) (t t'' t' : ι) : Prop :=
  ∀ p : T.Walk t t'', p.IsPath → t' ∈ p.support
structure IsTreeDecomposition [Fintype ι] (G : Hypergraph α β) (T : SimpleGraph ι)
    (τ : ι → Hypergraph α β) : Prop where
  isTree : T.IsTree
  le : ∀ t : ι, τ t ≤ G
  biUnion_eq : Hypergraph.biUnion Finset.univ τ = G
  edgeSet_inter_eq : ∀ ⦃t t' : ι⦄, t ≠ t' → (τ t ∩ τ t').edgeSet = ∅
  inter_le : ∀ ⦃t t' t'' : ι⦄, OnTreePath T t t'' t' → τ t ∩ τ t'' ≤ τ t'
noncomputable def treeDecompWidthPlusOne [Fintype ι] (τ : ι → Hypergraph α β) : ℕ :=
  sSup (Set.range fun t : ι ↦ (τ t).vertexSet.ncard)
noncomputable def treeWidthPlusOne (G : Hypergraph α β) : ℕ :=
  sInf {w : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → Hypergraph α β),
    IsTreeDecomposition G T τ ∧ treeDecompWidthPlusOne τ = w}
def mapIso (T : SimpleGraph ι) (e : ι ≃ ι') : T ≃g T.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := (SimpleGraph.Iso.map e T).map_rel_iff
theorem degree_map_equiv [Fintype ι] [Fintype ι'] (T : SimpleGraph ι) (e : ι ≃ ι') (v : ι)
    {inst₁ : Fintype ((T.map e.toEmbedding).neighborSet (e v))}
    {inst₂ : Fintype (T.neighborSet v)} :
    @SimpleGraph.degree _ (T.map e.toEmbedding) (e v) inst₁ =
      @SimpleGraph.degree _ T v inst₂ := by
  rw [← @SimpleGraph.ncard_neighborSet _ _ _ inst₁,
      ← @SimpleGraph.ncard_neighborSet _ _ _ inst₂]
  refine Set.ncard_congr (fun x _ ↦ e.symm x) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro x hx
    have hx' : (T.map e.toEmbedding).Adj (mapIso T e v) (mapIso T e (e.symm x)) := by
      change (T.map e.toEmbedding).Adj (e v) (e (e.symm x))
      rw [e.apply_symm_apply]
      exact hx
    exact (mapIso T e).map_rel_iff.1 hx'
  · intro y hy
    exact ⟨e y, (mapIso T e).map_rel_iff.2 hy, e.symm_apply_apply y⟩
open Classical in
theorem isLeaf_map [Fintype ι] [Fintype ι'] {T : SimpleGraph ι} (e : ι ≃ ι') (v : ι) :
    IsLeaf (T.map e.toEmbedding) (e v) ↔ IsLeaf T v := by
  unfold IsLeaf
  rw [degree_map_equiv T e v]
theorem leafSet_map [Fintype ι] [Fintype ι'] {T : SimpleGraph ι} (e : ι ≃ ι') :
    leafSet (T.map e.toEmbedding) = e '' leafSet T := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [leafSet, Set.mem_ofPred_eq, isLeaf_map, Set.mem_image, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right]
open Classical in
theorem IsTernaryTree.map [Fintype ι] [Fintype ι'] {T : SimpleGraph ι} (hT : IsTernaryTree T)
    (e : ι ≃ ι') : IsTernaryTree (T.map e.toEmbedding) where
  isTree := (mapIso T e).isTree_iff.1 hT.isTree
  degree_eq_one_or_three w := by
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [degree_map_equiv T e v]
    exact hT.degree_eq_one_or_three v
def relabelLabelling (e : ι ≃ ι') (α : ι → Sym2 ι → Set β) : ι' → Sym2 ι' → Set β :=
  fun v' f' ↦ α (e.symm v') (f'.map e.symm)
theorem isTreeIncidence_map {T : SimpleGraph ι} (e : ι ≃ ι') (v : ι) (f : Sym2 ι) :
    IsTreeIncidence (T.map e.toEmbedding) (e v) (f.map e) ↔ IsTreeIncidence T v f := by
  induction f using Sym2.ind with | _ x y =>
  change s(e x, e y) ∈ (T.map e.toEmbedding).edgeSet ∧ e v ∈ s(e x, e y) ↔
    s(x, y) ∈ T.edgeSet ∧ v ∈ s(x, y)
  simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff, e.injective.eq_iff]
  exact and_congr_left fun _ ↦ (mapIso T e).map_rel_iff
theorem IsTreeLabelling.relabel [Fintype ι] [Fintype ι'] {E : Set β} {κ : Set β → ℤ}
    {𝒜 : Set (Set β)} {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (h : IsTreeLabelling E κ 𝒜 T α) (e : ι ≃ ι') :
    IsTreeLabelling E κ 𝒜 (T.map e.toEmbedding) (relabelLabelling e α) where
  isTernaryTree := h.isTernaryTree.map e
  isEfficient {v' f'} hinc := by
    obtain ⟨v, rfl⟩ := e.surjective v'
    obtain ⟨f, rfl⟩ : ∃ f : Sym2 ι, Sym2.map e f = f' := by
      induction f' using Sym2.ind with | _ x' y' =>
      exact ⟨s(e.symm x', e.symm y'), by simp⟩
    rw [isTreeIncidence_map] at hinc
    simpa [relabelLabelling, Sym2.map_map] using h.isEfficient hinc
  compl_eq {u' v'} hadj := by
    obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨v, rfl⟩ := e.surjective v'
    have hadj' : T.Adj u v := (mapIso T e).map_rel_iff.1 hadj
    simpa [relabelLabelling] using h.compl_eq hadj'
  leaf_eq_or_union_eq {v' f'} hinc hleaf := by
    obtain ⟨v, rfl⟩ := e.surjective v'
    obtain ⟨f, rfl⟩ : ∃ f : Sym2 ι, Sym2.map e f = f' := by
      induction f' using Sym2.ind with | _ x' y' =>
      exact ⟨s(e.symm x', e.symm y'), by simp⟩
    rw [isTreeIncidence_map] at hinc
    rw [isLeaf_map] at hleaf
    simpa [relabelLabelling, Sym2.map_map] using h.leaf_eq_or_union_eq hinc hleaf
  degree_three_union_eq {v' e₁' e₂' e₃'} h₁ h₂ h₃ h12 h13 h23 := by
    obtain ⟨v, rfl⟩ := e.surjective v'
    obtain ⟨e₁, rfl⟩ : ∃ f : Sym2 ι, Sym2.map e f = e₁' := by
      induction e₁' using Sym2.ind with | _ x' y' => exact ⟨s(e.symm x', e.symm y'), by simp⟩
    obtain ⟨e₂, rfl⟩ : ∃ f : Sym2 ι, Sym2.map e f = e₂' := by
      induction e₂' using Sym2.ind with | _ x' y' => exact ⟨s(e.symm x', e.symm y'), by simp⟩
    obtain ⟨e₃, rfl⟩ : ∃ f : Sym2 ι, Sym2.map e f = e₃' := by
      induction e₃' using Sym2.ind with | _ x' y' => exact ⟨s(e.symm x', e.symm y'), by simp⟩
    rw [isTreeIncidence_map] at h₁ h₂ h₃
    simpa [relabelLabelling, Sym2.map_map] using
      h.degree_three_union_eq h₁ h₂ h₃ (ne_of_apply_ne _ h12) (ne_of_apply_ne _ h13)
        (ne_of_apply_ne _ h23)
theorem IsExactTreeLabelling.relabel [Fintype ι] [Fintype ι'] {E : Set β} {κ : Set β → ℤ}
    {𝒜 : Set (Set β)} {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (h : IsExactTreeLabelling E κ 𝒜 T α) (e : ι ≃ ι') :
    IsExactTreeLabelling E κ 𝒜 (T.map e.toEmbedding) (relabelLabelling e α) where
  isTreeLabelling := h.isTreeLabelling.relabel e
  isExactFork {t' e₁' e₂'} hf := by
    rcases hf with ⟨h₁, h₂, h12⟩
    obtain ⟨t, rfl⟩ := e.surjective t'
    obtain ⟨e₁, rfl⟩ : ∃ f : Sym2 ι, Sym2.map e f = e₁' := by
      induction e₁' using Sym2.ind with | _ x' y' => exact ⟨s(e.symm x', e.symm y'), by simp⟩
    obtain ⟨e₂, rfl⟩ : ∃ f : Sym2 ι, Sym2.map e f = e₂' := by
      induction e₂' using Sym2.ind with | _ x' y' => exact ⟨s(e.symm x', e.symm y'), by simp⟩
    rw [isTreeIncidence_map] at h₁ h₂
    simpa [IsExactFork, relabelLabelling, Sym2.map_map] using
      h.isExactFork ⟨h₁, h₂, ne_of_apply_ne _ h12⟩
theorem IsBranchDecomposition.relabel [Fintype ι] [Fintype ι'] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β} (h : IsBranchDecomposition G T τ) (e : ι ≃ ι') :
    IsBranchDecomposition G (T.map e.toEmbedding) (τ ∘ e.symm) where
  isTernaryTree := h.isTernaryTree.map e
  bijOn := by
    rw [leafSet_map]
    refine h.bijOn.comp ⟨?_, fun x _ y _ hxy ↦ e.symm.injective hxy, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    · rintro x hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
theorem branchEdgeOrder_map [Fintype ι] [Fintype ι'] (G : Hypergraph α β) (T : SimpleGraph ι)
    (τ : ι → β) (e : ι ≃ ι') (f : Sym2 ι) :
    branchEdgeOrder G (T.map e.toEmbedding) (τ ∘ e.symm) (f.map e) =
      branchEdgeOrder G T τ f := by
  classical
  simp only [branchEdgeOrder]
  congr 1
  ext v
  simp only [Set.mem_sep_iff, leafSet_map, Set.mem_image, exists_exists_and_eq_and,
    Function.comp_apply, Equiv.symm_apply_apply]
  refine and_congr_right fun _ ↦ exists_congr fun t₁ ↦ and_congr_right fun _ ↦
    exists_congr fun t₂ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ not_congr ?_
  let φ : (T.deleteEdges {f}) ≃g ((T.map e.toEmbedding).deleteEdges {f.map e}) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine and_congr (SimpleGraph.Iso.map e T).map_rel_iff (not_congr ?_)
        have : s(e x, e y) = Sym2.map e s(x, y) := rfl
        rw [this, (Sym2.map.injective e.injective).eq_iff] }
  exact ⟨fun ⟨w⟩ ↦ ⟨(w.map φ.symm.toHom).copy (e.symm_apply_apply _) (e.symm_apply_apply _)⟩,
    fun ⟨w⟩ ↦ ⟨w.map φ.toHom⟩⟩
theorem branchDecompWidth_map [Fintype ι] [Fintype ι'] (G : Hypergraph α β) (T : SimpleGraph ι)
    (τ : ι → β) (e : ι ≃ ι') :
    branchDecompWidth G (T.map e.toEmbedding) (τ ∘ e.symm) = branchDecompWidth G T τ := by
  simp only [branchDecompWidth]
  congr 1
  ext w
  simp only [Set.mem_image]
  constructor
  · rintro ⟨f', hf', rfl⟩
    obtain ⟨f, rfl⟩ : ∃ f : Sym2 ι, Sym2.map e f = f' := by
      induction f' using Sym2.ind with | _ x' y' =>
      exact ⟨s(e.symm x', e.symm y'), by simp⟩
    refine ⟨f, ?_, (branchEdgeOrder_map G T τ e f).symm⟩
    induction f using Sym2.ind with | _ x y =>
    have hf'' : (T.map e.toEmbedding).Adj (e x) (e y) := by
      simpa [SimpleGraph.mem_edgeSet] using hf'
    simpa [SimpleGraph.mem_edgeSet] using (SimpleGraph.Iso.map e T).map_rel_iff.1 hf''
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f.map e, ?_, branchEdgeOrder_map G T τ e f⟩
    induction f using Sym2.ind with | _ x y =>
    have hf' : T.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using hf
    simpa [SimpleGraph.mem_edgeSet] using (SimpleGraph.Iso.map e T).map_rel_iff.2 hf'
theorem branchWidth_le_of_isBranchDecomposition [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β} (h : IsBranchDecomposition G T τ) :
    branchWidth G ≤ branchDecompWidth G T τ := by
  let e := Fintype.equivFin ι
  apply Nat.sInf_le
  exact ⟨Fin (Fintype.card ι), inferInstance, T.map e.toEmbedding, τ ∘ e.symm,
    h.relabel e, branchDecompWidth_map G T τ e⟩
theorem onTreePath_map {T : SimpleGraph ι} (e : ι ≃ ι') {t₁ t₂ t : ι} :
    OnTreePath (T.map e.toEmbedding) (e t₁) (e t₂) (e t) ↔ OnTreePath T t₁ t₂ t := by
  constructor
  · intro h p hp
    have hp' : (p.map (mapIso T e).toHom).IsPath := hp.map (mapIso T e).injective
    have hm : e t ∈ (p.map (mapIso T e).toHom).support := h (p.map (mapIso T e).toHom) hp'
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
    obtain ⟨x, hx, hxe⟩ := hm
    exact e.injective hxe ▸ hx
  · intro h p hp
    have he₁ : (mapIso T e).symm.toHom (e t₁) = t₁ := e.symm_apply_apply t₁
    have he₂ : (mapIso T e).symm.toHom (e t₂) = t₂ := e.symm_apply_apply t₂
    have hq : ((p.map (mapIso T e).symm.toHom).copy he₁ he₂).IsPath := by
      rw [SimpleGraph.Walk.isPath_copy]
      exact hp.map (mapIso T e).symm.injective
    have hm : t ∈ ((p.map (mapIso T e).symm.toHom).copy he₁ he₂).support := h _ hq
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hm
    obtain ⟨x, hx, hxe⟩ := hm
    have : x = e t := by
      apply e.symm.injective
      change e.symm x = t at hxe
      rw [hxe, e.symm_apply_apply]
    exact this ▸ hx
theorem IsTreeDecomposition.relabel [Fintype ι] [Fintype ι'] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ) (e : ι ≃ ι') :
    IsTreeDecomposition G (T.map e.toEmbedding) (τ ∘ e.symm) where
  isTree := (SimpleGraph.Iso.map e T).isTree_iff.1 h.isTree
  le t' := h.le (e.symm t')
  biUnion_eq := by
    rw [← h.biUnion_eq]
    apply Hypergraph.ext <;> ext v <;> simp only [biUnion, Set.mem_iUnion, Finset.mem_univ, true_and, Function.comp_apply]
    · exact e.symm.exists_congr (fun _ ↦ Iff.rfl)
    · exact e.symm.exists_congr (fun _ ↦ Iff.rfl)
    · exact e.symm.exists_congr (fun _ ↦ Iff.rfl)
  edgeSet_inter_eq t₁ t₂ hne := h.edgeSet_inter_eq (e.symm.injective.ne hne)
  inter_le {t₁ t₂ t₃} hp := by
    apply h.inter_le
    rw [← onTreePath_map e]
    simpa using hp
theorem treeDecompWidthPlusOne_comp_equiv [Fintype ι] [Fintype ι'] (τ : ι → Hypergraph α β)
    (e : ι ≃ ι') :
    treeDecompWidthPlusOne (τ ∘ e.symm) = treeDecompWidthPlusOne τ := by
  simp only [treeDecompWidthPlusOne]
  congr 1
  ext n
  simp only [Set.mem_range, Function.comp_apply]
  exact e.symm.exists_congr (fun _ ↦ Iff.rfl)
theorem treeWidthPlusOne_le_of_isTreeDecomposition [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ) :
    treeWidthPlusOne G ≤ treeDecompWidthPlusOne τ := by
  let e := Fintype.equivFin ι
  apply Nat.sInf_le
  exact ⟨Fin (Fintype.card ι), inferInstance, T.map e.toEmbedding, τ ∘ e.symm,
    h.relabel e, treeDecompWidthPlusOne_comp_equiv τ e⟩
end GM10
end GraphMinor
end
section
namespace GraphMinor.GM10
open Hypergraph
def Theorem52Statement : Prop :=
  ∀ {α β : Type} (G : Hypergraph α β),
    tangleNumber G ≤ treeWidthPlusOne G ∧ 2 * treeWidthPlusOne G ≤ 3 * tangleNumber G
end GraphMinor.GM10
end
section
namespace GraphMinor
variable {α β ι : Type}
namespace Hypergraph
@[simp]
theorem union_inc (G₁ G₂ : Hypergraph α β) (e : β) (v : α) :
    (G₁ ∪ G₂).Inc e v ↔ G₁.Inc e v ∨ G₂.Inc e v := Iff.rfl
@[simp]
theorem inter_inc (G₁ G₂ : Hypergraph α β) (e : β) (v : α) :
    (G₁ ∩ G₂).Inc e v ↔ G₁.Inc e v ∧ G₂.Inc e v := Iff.rfl
theorem inter_comm (G₁ G₂ : Hypergraph α β) : G₁ ∩ G₂ = G₂ ∩ G₁ :=
  Hypergraph.ext (Set.inter_comm _ _) (Set.inter_comm _ _) (funext₂ fun _ _ ↦ propext and_comm)
theorem union_comm (G₁ G₂ : Hypergraph α β) : G₁ ∪ G₂ = G₂ ∪ G₁ :=
  Hypergraph.ext (Set.union_comm _ _) (Set.union_comm _ _) (funext₂ fun _ _ ↦ propext or_comm)
theorem IsSeparation.symm {G G₁ G₂ : Hypergraph α β} (h : G.IsSeparation G₁ G₂) :
    G.IsSeparation G₂ G₁ where
  left_le := h.right_le
  right_le := h.left_le
  union_eq := (union_comm G₂ G₁).trans h.union_eq
  edgeSet_inter_eq := by rw [inter_comm, h.edgeSet_inter_eq]
end Hypergraph
namespace RootedHypergraph
end RootedHypergraph
namespace GM04
namespace RootedTree
end RootedTree
open Hypergraph
namespace IsTreeDecomposition
end IsTreeDecomposition
end GM04
end GraphMinor
end
section
namespace GraphMinor.GM10
open Hypergraph
variable {α β : Type}
@[simp]
theorem bot_vertexSet : (⊥ : Hypergraph α β).vertexSet = ∅ := rfl
@[simp]
theorem bot_edgeSet : (⊥ : Hypergraph α β).edgeSet = ∅ := rfl
@[simp]
theorem inter_edgeSet (A B : Hypergraph α β) : (A ∩ B).edgeSet = A.edgeSet ∩ B.edgeSet := rfl
@[simp]
theorem inter_vertexSet (A B : Hypergraph α β) : (A ∩ B).vertexSet = A.vertexSet ∩ B.vertexSet := rfl
@[simp]
theorem bot_inc (e : β) (v : α) : ¬ (⊥ : Hypergraph α β).Inc e v := id
@[simp]
theorem union_vertexSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∪ G₂).vertexSet = G₁.vertexSet ∪ G₂.vertexSet := rfl
@[simp]
theorem union_edgeSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∪ G₂).edgeSet = G₁.edgeSet ∪ G₂.edgeSet := rfl
@[simp]
theorem union_inc (G₁ G₂ : Hypergraph α β) (e : β) (v : α) :
    (G₁ ∪ G₂).Inc e v ↔ G₁.Inc e v ∨ G₂.Inc e v := Iff.rfl
@[simp]
theorem inter_inc (G₁ G₂ : Hypergraph α β) (e : β) (v : α) :
    (G₁ ∩ G₂).Inc e v ↔ G₁.Inc e v ∧ G₂.Inc e v := Iff.rfl
theorem union_comm (G₁ G₂ : Hypergraph α β) : G₁ ∪ G₂ = G₂ ∪ G₁ := by
  apply Hypergraph.ext <;> ext <;> simp [Set.union_comm, or_comm]
theorem union_assoc (G₁ G₂ G₃ : Hypergraph α β) : G₁ ∪ G₂ ∪ G₃ = G₁ ∪ (G₂ ∪ G₃) := by
  apply Hypergraph.ext <;> ext <;> simp [Set.union_assoc, or_assoc]
theorem union_self (G : Hypergraph α β) : G ∪ G = G := by
  apply Hypergraph.ext <;> ext <;> simp
theorem inc_iff_of_le {H G : Hypergraph α β} (h : H ≤ G) {e : β} {v : α} (he : e ∈ H.edgeSet) :
    H.Inc e v ↔ G.Inc e v := by
  have := Set.ext_iff.1 (h.ends_eq e he) v
  exact this.symm
theorem inc_of_le {H G : Hypergraph α β} (h : H ≤ G) {e : β} {v : α} (hinc : H.Inc e v) :
    G.Inc e v :=
  (inc_iff_of_le h (H.edge_mem_of_inc hinc)).1 hinc
theorem eq_of_le_of_vertexSet_eq_of_edgeSet_eq {H₁ H₂ G : Hypergraph α β}
    (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) (hV : H₁.vertexSet = H₂.vertexSet)
    (hE : H₁.edgeSet = H₂.edgeSet) : H₁ = H₂ := by
  refine Hypergraph.ext hV hE ?_
  funext e v
  apply propext
  by_cases he : e ∈ H₁.edgeSet
  · rw [inc_iff_of_le h₁ he, inc_iff_of_le h₂ (hE ▸ he)]
  · constructor <;> intro h
    · exact (he (H₁.edge_mem_of_inc h)).elim
    · exact (he (hE.symm ▸ H₂.edge_mem_of_inc h)).elim
theorem le_iff_of_le {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) :
    H₁ ≤ H₂ ↔ H₁.vertexSet ⊆ H₂.vertexSet ∧ H₁.edgeSet ⊆ H₂.edgeSet := by
  refine ⟨fun h ↦ ⟨h.vertexSet_subset, h.edgeSet_subset⟩, fun ⟨hV, hE⟩ ↦ ⟨hV, hE, fun e he ↦ ?_⟩⟩
  rw [← h₂.ends_eq e (hE he), ← h₁.ends_eq e he]
theorem union_le {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) : H₁ ∪ H₂ ≤ G where
  vertexSet_subset := Set.union_subset h₁.vertexSet_subset h₂.vertexSet_subset
  edgeSet_subset := Set.union_subset h₁.edgeSet_subset h₂.edgeSet_subset
  ends_eq e he := by
    ext v
    simp only [ends, Set.mem_ofPred_eq, union_inc]
    rcases he with he₁ | he₂
    · exact ⟨fun h ↦ Or.inl ((inc_iff_of_le h₁ he₁).2 h),
        fun h ↦ h.elim (inc_of_le h₁) (inc_of_le h₂)⟩
    · exact ⟨fun h ↦ Or.inr ((inc_iff_of_le h₂ he₂).2 h),
        fun h ↦ h.elim (inc_of_le h₁) (inc_of_le h₂)⟩
theorem le_union_left {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) :
    H₁ ≤ H₁ ∪ H₂ :=
  (le_iff_of_le h₁ (union_le h₁ h₂)).2 ⟨Set.subset_union_left, Set.subset_union_left⟩
theorem le_union_right {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) :
    H₂ ≤ H₁ ∪ H₂ :=
  (le_iff_of_le h₂ (union_le h₁ h₂)).2 ⟨Set.subset_union_right, Set.subset_union_right⟩
theorem inter_le {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) : H₁ ∩ H₂ ≤ G where
  vertexSet_subset := Set.inter_subset_left.trans h₁.vertexSet_subset
  edgeSet_subset := Set.inter_subset_left.trans h₁.edgeSet_subset
  ends_eq e he := by
    ext v
    simp only [ends, Set.mem_ofPred_eq, inter_inc]
    rw [inc_iff_of_le h₁ he.1, inc_iff_of_le h₂ he.2, and_self]
theorem inter_le_left {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) :
    H₁ ∩ H₂ ≤ H₁ :=
  (le_iff_of_le (inter_le h₁ h₂) h₁).2 ⟨Set.inter_subset_left, Set.inter_subset_left⟩
theorem eq_of_le_of_ncard_eq {H₁ H₂ : Hypergraph α β} (h : H₁ ≤ H₂)
    (hV : H₂.vertexSet.ncard ≤ H₁.vertexSet.ncard)
    (hE : H₂.edgeSet.ncard ≤ H₁.edgeSet.ncard) : H₁ = H₂ := by
  have hV_eq : H₁.vertexSet = H₂.vertexSet :=
    Set.eq_of_subset_of_ncard_le h.vertexSet_subset hV H₂.vertexSet_finite
  have hE_eq : H₁.edgeSet = H₂.edgeSet :=
    Set.eq_of_subset_of_ncard_le h.edgeSet_subset hE H₂.edgeSet_finite
  exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq h le_rfl hV_eq hE_eq






theorem separationOrder_comm (A B : Hypergraph α β) :
    separationOrder A B = separationOrder B A := by
  simp [separationOrder, Set.inter_comm]
theorem _root_.GraphMinor.Hypergraph.IsSeparation.vertexSet_union {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) : A.vertexSet ∪ B.vertexSet = G.vertexSet :=
  congrArg Hypergraph.vertexSet h.union_eq
theorem _root_.GraphMinor.Hypergraph.IsSeparation.edgeSet_union {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) : A.edgeSet ∪ B.edgeSet = G.edgeSet :=
  congrArg Hypergraph.edgeSet h.union_eq
theorem _root_.GraphMinor.Hypergraph.IsSeparation.disjoint_edgeSet {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) : Disjoint A.edgeSet B.edgeSet :=
  Set.disjoint_iff_inter_eq_empty.2 h.edgeSet_inter_eq
theorem _root_.GraphMinor.Hypergraph.IsSeparation.notMem_edgeSet_left {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) {e : β} (he : e ∈ B.edgeSet) : e ∉ A.edgeSet :=
  Set.disjoint_right.1 h.disjoint_edgeSet he
theorem _root_.GraphMinor.Hypergraph.IsSeparation.notMem_edgeSet_right {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) {e : β} (he : e ∈ A.edgeSet) : e ∉ B.edgeSet :=
  Set.disjoint_left.1 h.disjoint_edgeSet he
theorem isSeparation_iff_of_le {G A B : Hypergraph α β} (hA : A ≤ G) (hB : B ≤ G) :
    G.IsSeparation A B ↔
      A.vertexSet ∪ B.vertexSet = G.vertexSet ∧
      A.edgeSet ∪ B.edgeSet = G.edgeSet ∧
      A.edgeSet ∩ B.edgeSet = ∅ := by
  refine ⟨fun h ↦ ⟨h.vertexSet_union, h.edgeSet_union, h.edgeSet_inter_eq⟩,
    fun ⟨hV, hE, hI⟩ ↦ ⟨hA, hB, ?_, hI⟩⟩
  exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq (union_le hA hB) le_rfl hV hE
theorem _root_.GraphMinor.Hypergraph.IsSeparation.union_inter {G A B A' B' : Hypergraph α β}
    (h : G.IsSeparation A B) (h' : G.IsSeparation A' B') :
    G.IsSeparation (A ∪ A') (B ∩ B') := by
  have h1 : A ∪ A' ≤ G := union_le h.left_le h'.left_le
  have h2 : B ∩ B' ≤ G := inter_le h.right_le h'.right_le
  rw [isSeparation_iff_of_le h1 h2]
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [union_vertexSet, inter_vertexSet, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ((hv | hv) | ⟨hv, _⟩)
      · exact h.left_le.vertexSet_subset hv
      · exact h'.left_le.vertexSet_subset hv
      · exact h.right_le.vertexSet_subset hv
    · intro hv
      have hv1 : v ∈ A.vertexSet ∪ B.vertexSet := by rwa [h.vertexSet_union]
      have hv2 : v ∈ A'.vertexSet ∪ B'.vertexSet := by rwa [h'.vertexSet_union]
      rcases hv1 with hvA | hvB <;> rcases hv2 with hvA' | hvB' <;> tauto
  · ext e
    simp only [union_edgeSet, inter_edgeSet, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ((he | he) | ⟨he, _⟩)
      · exact h.left_le.edgeSet_subset he
      · exact h'.left_le.edgeSet_subset he
      · exact h.right_le.edgeSet_subset he
    · intro he
      have he1 : e ∈ A.edgeSet ∪ B.edgeSet := by rwa [h.edgeSet_union]
      have he2 : e ∈ A'.edgeSet ∪ B'.edgeSet := by rwa [h'.edgeSet_union]
      rcases he1 with heA | heB <;> rcases he2 with heA' | heB' <;> tauto
  · ext e
    change e ∈ (A.edgeSet ∪ A'.edgeSet) ∩ (B.edgeSet ∩ B'.edgeSet) ↔ e ∈ (∅ : Set β)
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
    rintro ⟨he | he, heB, heB'⟩
    · exact h.notMem_edgeSet_right he heB
    · exact h'.notMem_edgeSet_right he heB'
theorem deleteEdges_le (G : Hypergraph α β) (F : Set β) : G.deleteEdges F ≤ G where
  vertexSet_subset := subset_rfl
  edgeSet_subset := Set.sdiff_subset
  ends_eq e he := by
    ext v
    simp [ends, deleteEdges, he.2]
theorem deleteVertices_le (G : Hypergraph α β) (X : Set α) : G.deleteVertices X ≤ G where
  vertexSet_subset := Set.sdiff_subset
  edgeSet_subset _ h := h.1
  ends_eq e he := by
    ext v
    exact ⟨fun h ↦ ⟨h, he.2⟩, fun h ↦ h.1⟩
theorem edgeHypergraph_le {G : Hypergraph α β} {e : β} (he : e ∈ G.edgeSet) :
    edgeHypergraph G e ≤ G where
  vertexSet_subset _ h := G.vertex_mem_of_inc h
  edgeSet_subset := Set.singleton_subset_iff.2 he
  ends_eq e' he' := by
    rcases Set.mem_singleton_iff.1 he' with rfl
    ext v
    simp [ends, edgeHypergraph]
theorem vertexHypergraph_le {G : Hypergraph α β} {v : α} (hv : v ∈ G.vertexSet) :
    (vertexHypergraph v : Hypergraph α β) ≤ G where
  vertexSet_subset := Set.singleton_subset_iff.2 hv
  edgeSet_subset := Set.empty_subset _
  ends_eq _ h := h.elim
theorem isSeparation_edgeHypergraph_deleteEdges {G : Hypergraph α β} {e : β}
    (he : e ∈ G.edgeSet) :
    G.IsSeparation (edgeHypergraph G e) (G.deleteEdges {e}) := by
  rw [isSeparation_iff_of_le (edgeHypergraph_le he) (deleteEdges_le G {e})]
  refine ⟨?_, ?_, ?_⟩
  · exact Set.union_eq_right.2 fun _ hv ↦ G.vertex_mem_of_inc hv
  · simpa [edgeHypergraph, deleteEdges] using Set.insert_sdiff_self_of_mem he
  · simp [edgeHypergraph, deleteEdges]
theorem separationOrder_edgeHypergraph_deleteEdges (G : Hypergraph α β) (e : β) :
    separationOrder (edgeHypergraph G e) (G.deleteEdges {e}) = edgeSize G e := by
  have : G.ends e ⊆ G.vertexSet := fun _ h ↦ G.vertex_mem_of_inc h
  simp [separationOrder, edgeHypergraph, deleteEdges, edgeSize, Set.inter_eq_left.2 this]
theorem isSeparation_vertexHypergraph_deleteVertices {G : Hypergraph α β} {v : α}
    (hv : v ∈ G.vertexSet) (hiso : ∀ e, ¬ G.Inc e v) :
    G.IsSeparation (vertexHypergraph v) (G.deleteVertices {v}) := by
  rw [isSeparation_iff_of_le (vertexHypergraph_le hv) (deleteVertices_le G {v})]
  refine ⟨?_, ?_, ?_⟩
  · simpa [vertexHypergraph, deleteVertices] using Set.insert_sdiff_self_of_mem hv
  · ext e
    simp [vertexHypergraph, deleteVertices, hiso e]
  · simp [vertexHypergraph, deleteVertices]
theorem separationOrder_vertexHypergraph_deleteVertices (G : Hypergraph α β) (v : α) :
    separationOrder (vertexHypergraph v) (G.deleteVertices {v}) = 0 := by
  simp [separationOrder, vertexHypergraph, deleteVertices]
theorem IsTangle.order_le_ncard_vertexSet {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯) :
    θ ≤ G.vertexSet.ncard := by
  by_contra! hlt
  have hsep : G.IsSeparation G (G.deleteEdges G.edgeSet) := by
    rw [isSeparation_iff_of_le le_rfl (deleteEdges_le G G.edgeSet)]
    simp [deleteEdges]
  have hord : separationOrder G (G.deleteEdges G.edgeSet) < θ := by
    simpa [separationOrder, deleteEdges] using hlt
  rcases h𝒯.axiom1 hsep hord with h1 | h2
  · exact h𝒯.axiom3 h1 rfl
  · exact h𝒯.axiom3 h2 rfl
theorem bddAbove_tangle_orders (G : Hypergraph α β) :
    BddAbove {θ : ℕ | ∃ 𝒯, IsTangle G θ 𝒯} :=
  ⟨G.vertexSet.ncard, fun _ ⟨_, h𝒯⟩ ↦ h𝒯.order_le_ncard_vertexSet⟩
theorem IsTangle.le_tangleNumber {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯) :
    θ ≤ tangleNumber G :=
  le_csSup (bddAbove_tangle_orders G) ⟨𝒯, h𝒯⟩
theorem IsTangle.truncation {G : Hypergraph α β} {θ θ' : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    (h1 : 1 ≤ θ') (hle : θ' ≤ θ) :
    IsTangle G θ' (truncation 𝒯 θ') where
  one_le := h1
  isSeparation _ _ h := h𝒯.isSeparation h.1
  order_lt _ _ h := h.2
  axiom1 A B hsep hord := by
    rcases h𝒯.axiom1 hsep (hord.trans_le hle) with h | h
    · exact Or.inl ⟨h, hord⟩
    · exact Or.inr ⟨h, by rwa [separationOrder_comm]⟩
  axiom2 _ _ _ _ _ _ h1 h2 h3 := h𝒯.axiom2 h1.1 h2.1 h3.1
  axiom3 _ _ h := h𝒯.axiom3 h.1
theorem exists_isTangle_of_le_tangleNumber {G : Hypergraph α β} {θ : ℕ}
    (h1 : 1 ≤ θ) (hle : θ ≤ tangleNumber G) :
    ∃ 𝒯, IsTangle G θ 𝒯 := by
  have hne : {θ' : ℕ | ∃ 𝒯, IsTangle G θ' 𝒯}.Nonempty := by
    by_contra! hemp
    have : tangleNumber G = 0 := by simp [tangleNumber, hemp]
    omega
  obtain ⟨𝒯, h𝒯⟩ := Nat.sSup_mem hne (bddAbove_tangle_orders G)
  exact ⟨truncation 𝒯 θ, h𝒯.truncation h1 hle⟩
theorem theorem_2_2_proof {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B A' B' : Hypergraph α β} (hAB : (A, B) ∈ 𝒯) (hA'B' : (A', B') ∈ 𝒯)
    (hord : separationOrder (A ∪ A') (B ∩ B') < θ) :
    (A ∪ A', B ∩ B') ∈ 𝒯 := by
  have hsep1 := h𝒯.isSeparation hAB
  have hsep2 := h𝒯.isSeparation hA'B'
  have hsep : G.IsSeparation (A ∪ A') (B ∩ B') := hsep1.union_inter hsep2
  rcases h𝒯.axiom1 hsep hord with h | h
  · exact h
  · exfalso
    exact h𝒯.axiom2 hAB hA'B' h hsep.union_eq
theorem theorem_2_3_proof {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯) (hθ : 2 ≤ θ)
    {A₁ B₁ A₂ B₂ A₃ B₃ : Hypergraph α β}
    (h₁ : (A₁, B₁) ∈ 𝒯) (h₂ : (A₂, B₂) ∈ 𝒯) (h₃ : (A₃, B₃) ∈ 𝒯) :
    (A₁ ∪ A₂ ∪ A₃).edgeSet ≠ G.edgeSet := by
  intro hE_bad
  let S : Set ℕ :=
    {n : ℕ | ∃ A₁' B₁', (A₁', B₁') ∈ 𝒯 ∧ (A₁' ∪ A₂ ∪ A₃).edgeSet = G.edgeSet ∧
      A₁'.vertexSet.ncard = n}
  have hSne : S.Nonempty := ⟨A₁.vertexSet.ncard, A₁, B₁, h₁, hE_bad, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨G.vertexSet.ncard, ?_⟩
    rintro n ⟨A₁', B₁', h1', -, rfl⟩
    exact Set.ncard_le_ncard (h𝒯.isSeparation h1').left_le.vertexSet_subset G.vertexSet_finite
  obtain ⟨A₁', B₁', h₁', hE', hmax⟩ := Nat.sSup_mem hSne hSbdd
  have hle_max : ∀ A₁'' B₁'', (A₁'', B₁'') ∈ 𝒯 → (A₁'' ∪ A₂ ∪ A₃).edgeSet = G.edgeSet →
      A₁''.vertexSet.ncard ≤ A₁'.vertexSet.ncard := by
    intro A₁'' B₁'' hm hE''
    rw [hmax]
    exact le_csSup hSbdd ⟨A₁'', B₁'', hm, hE'', rfl⟩
  have hU_le : A₁' ∪ A₂ ∪ A₃ ≤ G :=
    union_le (union_le (h𝒯.isSeparation h₁').left_le (h𝒯.isSeparation h₂).left_le)
      (h𝒯.isSeparation h₃).left_le
  have hU_ne : A₁' ∪ A₂ ∪ A₃ ≠ G := h𝒯.axiom2 h₁' h₂ h₃
  have hV_ne : (A₁' ∪ A₂ ∪ A₃).vertexSet ≠ G.vertexSet := by
    intro hV'
    exact hU_ne (eq_of_le_of_vertexSet_eq_of_edgeSet_eq hU_le le_rfl hV' hE')
  obtain ⟨v, hvG, hv_not⟩ := Set.exists_of_ssubset
    (ssubset_of_subset_of_ne hU_le.vertexSet_subset hV_ne)
  have hiso : ∀ e, ¬ G.Inc e v := by
    intro e hinc
    have he : e ∈ (A₁' ∪ A₂ ∪ A₃).edgeSet := hE'.symm ▸ G.edge_mem_of_inc hinc
    have hinc' : (A₁' ∪ A₂ ∪ A₃).Inc e v := (inc_iff_of_le hU_le he).2 hinc
    exact hv_not ((A₁' ∪ A₂ ∪ A₃).vertex_mem_of_inc hinc')
  let K : Hypergraph α β := vertexHypergraph v
  have hsepK : G.IsSeparation K (G.deleteVertices {v}) :=
    isSeparation_vertexHypergraph_deleteVertices hvG hiso
  have hordK : separationOrder K (G.deleteVertices {v}) < θ := by
    rw [separationOrder_vertexHypergraph_deleteVertices]
    omega
  have hKG_not : (G.deleteVertices {v}, K) ∉ 𝒯 := by
    intro hGK
    have hsepKG : G.IsSeparation K G := by
      rw [isSeparation_iff_of_le (vertexHypergraph_le hvG) le_rfl]
      simp [vertexHypergraph, Set.insert_eq_of_mem hvG]
    have hordKG : separationOrder K G < θ := by
      have : (K ∩ G).vertexSet = {v} := by
        simp [K, vertexHypergraph, Set.singleton_subset_iff.2 hvG]
      rw [separationOrder, this, Set.ncard_singleton]
      exact hθ
    have hGK_full_not : (G, K) ∉ 𝒯 := by
      intro hGK_full
      apply h𝒯.axiom2 hGK_full hGK_full hGK_full
      simp [union_self]
    have hKG_mem : (K, G) ∈ 𝒯 := (h𝒯.axiom1 hsepKG hordKG).resolve_right hGK_full_not
    apply h𝒯.axiom2 hGK hKG_mem hKG_mem
    rw [union_assoc, union_self, union_comm, hsepK.union_eq]
  have hKG : (K, G.deleteVertices {v}) ∈ 𝒯 :=
    (h𝒯.axiom1 hsepK hordK).resolve_right hKG_not
  have hord_union : separationOrder (K ∪ A₁') ((G.deleteVertices {v}) ∩ B₁') < θ := by
    have hsub : ((K ∪ A₁') ∩ (G.deleteVertices {v} ∩ B₁')).vertexSet ⊆
        (A₁' ∩ B₁').vertexSet := by
      intro x hx
      simp only [inter_vertexSet, union_vertexSet, K, vertexHypergraph, deleteVertices,
        Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff] at hx ⊢
      rcases hx with ⟨rfl | hxA, ⟨_, hne⟩, hxB⟩
      · exact (hne rfl).elim
      · exact ⟨hxA, hxB⟩
    have hle_ord : separationOrder (K ∪ A₁') ((G.deleteVertices {v}) ∩ B₁') ≤
        separationOrder A₁' B₁' :=
      Set.ncard_le_ncard hsub ((A₁' ∩ B₁').vertexSet_finite)
    exact hle_ord.trans_lt (h𝒯.order_lt h₁')
  have hKA_mem : (K ∪ A₁', (G.deleteVertices {v}) ∩ B₁') ∈ 𝒯 :=
    theorem_2_2_proof h𝒯 hKG h₁' hord_union
  have hKA_edge : ((K ∪ A₁') ∪ A₂ ∪ A₃).edgeSet = G.edgeSet := by
    simpa [K, vertexHypergraph] using hE'
  have hv_not_A₁ : v ∉ A₁'.vertexSet := fun hvA ↦ hv_not (Or.inl (Or.inl hvA))
  have hcard : (K ∪ A₁').vertexSet.ncard = A₁'.vertexSet.ncard + 1 := by
    change ({v} ∪ A₁'.vertexSet).ncard = A₁'.vertexSet.ncard + 1
    rw [Set.singleton_union, Set.ncard_insert_of_notMem hv_not_A₁ A₁'.vertexSet_finite]
  have := hle_max (K ∪ A₁') ((G.deleteVertices {v}) ∩ B₁') hKA_mem hKA_edge
  omega
theorem theorem_2_4_proof {G : Hypergraph α β} {θ : ℕ} (hθ : 1 ≤ θ) {e : β}
    (he : e ∈ G.edgeSet) (hsize : θ ≤ edgeSize G e) :
    IsTangle G θ
      {p | G.IsSeparation p.1 p.2 ∧ separationOrder p.1 p.2 < θ ∧ e ∈ p.2.edgeSet} where
  one_le := hθ
  isSeparation _ _ h := h.1
  order_lt _ _ h := h.2.1
  axiom1 A B hsep hord := by
    have heAB : e ∈ A.edgeSet ∪ B.edgeSet := hsep.edgeSet_union.symm ▸ he
    rcases heAB with heA | heB
    · exact Or.inr ⟨hsep.symm, by rwa [separationOrder_comm], heA⟩
    · exact Or.inl ⟨hsep, hord, heB⟩
  axiom2 A₁ B₁ A₂ B₂ A₃ B₃ h1 h2 h3 hU := by
    have he1 : e ∉ A₁.edgeSet := h1.1.notMem_edgeSet_left h1.2.2
    have he2 : e ∉ A₂.edgeSet := h2.1.notMem_edgeSet_left h2.2.2
    have he3 : e ∉ A₃.edgeSet := h3.1.notMem_edgeSet_left h3.2.2
    have heU : e ∈ (A₁ ∪ A₂ ∪ A₃).edgeSet := hU.symm ▸ he
    simp only [union_edgeSet, Set.mem_union] at heU
    tauto
  axiom3 A B h hVA := by
    rcases h with ⟨hsep, hord, heB⟩
    dsimp only at hsep hord heB
    have hends : G.ends e ⊆ (A ∩ B).vertexSet := by
      intro v hv
      have hvG : v ∈ A.vertexSet := hVA.symm ▸ G.vertex_mem_of_inc hv
      have hvB : v ∈ B.vertexSet := B.vertex_mem_of_inc ((inc_iff_of_le hsep.right_le heB).2 hv)
      exact ⟨hvG, hvB⟩
    have hle : edgeSize G e ≤ separationOrder A B :=
      Set.ncard_le_ncard hends (A ∩ B).vertexSet_finite
    omega
theorem theorem_2_5_proof (G : Hypergraph α β) :
    (∃ θ 𝒯, IsTangle G θ 𝒯) ↔ G.vertexSet.Nonempty := by
  constructor
  · rintro ⟨θ, 𝒯, h𝒯⟩
    have h1 := h𝒯.one_le
    have h2 := h𝒯.order_le_ncard_vertexSet
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  · rintro ⟨v, hv⟩
    refine ⟨1, {p | G.IsSeparation p.1 p.2 ∧ separationOrder p.1 p.2 < 1 ∧ v ∈ p.2.vertexSet},
      ⟨le_rfl, fun _ _ h ↦ h.1, fun _ _ h ↦ h.2.1, ?_, ?_, ?_⟩⟩
    · intro A B hsep hord
      have hvAB : v ∈ A.vertexSet ∪ B.vertexSet := hsep.vertexSet_union.symm ▸ hv
      rcases hvAB with hvA | hvB
      · exact Or.inr ⟨hsep.symm, by rwa [separationOrder_comm], hvA⟩
      · exact Or.inl ⟨hsep, hord, hvB⟩
    · intro A₁ B₁ A₂ B₂ A₃ B₃ h1 h2 h3 hU
      have notMem_left : ∀ {A B : Hypergraph α β}, G.IsSeparation A B → separationOrder A B < 1 →
          v ∈ B.vertexSet → v ∉ A.vertexSet := by
        intro A B _ hord hvB hvA
        dsimp only [separationOrder] at hord
        have hemp : (A ∩ B).vertexSet = ∅ :=
          (Set.ncard_eq_zero (A ∩ B).vertexSet_finite).1 (by omega)
        exact Set.notMem_empty v (hemp ▸ ⟨hvA, hvB⟩)
      have hv1 := notMem_left h1.1 h1.2.1 h1.2.2
      have hv2 := notMem_left h2.1 h2.2.1 h2.2.2
      have hv3 := notMem_left h3.1 h3.2.1 h3.2.2
      have hvU : v ∈ (A₁ ∪ A₂ ∪ A₃).vertexSet := hU.symm ▸ hv
      simp only [union_vertexSet, Set.mem_union] at hvU
      tauto
    · intro A B ⟨_, hord, hvB⟩ hVA
      dsimp only [separationOrder] at hord hvB
      have hemp : (A ∩ B).vertexSet = ∅ :=
        (Set.ncard_eq_zero (A ∩ B).vertexSet_finite).1 (by omega)
      exact Set.notMem_empty v (hemp ▸ ⟨hVA.symm ▸ hv, hvB⟩)
theorem theorem_2_7_proof {G : Hypergraph α β} {θ : ℕ} (hθ : 1 ≤ θ)
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)}
    (hsep : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → G.IsSeparation A B)
    (hord : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → separationOrder A B < θ)
    (hax1 : TangleAxiom1 G θ 𝒯) (hax2 : TangleAxiom2 G 𝒯) :
    IsTangle G θ 𝒯 ↔
      ∀ e ∈ G.edgeSet, edgeSize G e < θ →
        (edgeHypergraph G e, G.deleteEdges {e}) ∈ 𝒯 := by
  constructor
  · intro h𝒯 e he hsize
    have hs := isSeparation_edgeHypergraph_deleteEdges he
    have ho : separationOrder (edgeHypergraph G e) (G.deleteEdges {e}) < θ := by
      rwa [separationOrder_edgeHypergraph_deleteEdges]
    rcases h𝒯.axiom1 hs ho with h | h
    · exact h
    · exfalso
      exact h𝒯.axiom3 h rfl
  · intro hKe
    refine ⟨hθ, hsep, hord, hax1, hax2, ?_⟩
    unfold TangleAxiom3
    by_contra! hnot3
    rcases hnot3 with ⟨A₀, B₀, hAB₀, hVA₀⟩
    let S : Set ℕ := {n : ℕ | ∃ A B, (A, B) ∈ 𝒯 ∧ A.vertexSet = G.vertexSet ∧ B.edgeSet.ncard = n}
    have hSne : S.Nonempty := ⟨B₀.edgeSet.ncard, A₀, B₀, hAB₀, hVA₀, rfl⟩
    obtain ⟨A, B, hAB, hVA, hmin⟩ := Nat.sInf_mem hSne
    have hle_min : ∀ A' B', (A', B') ∈ 𝒯 → A'.vertexSet = G.vertexSet →
        B.edgeSet.ncard ≤ B'.edgeSet.ncard := by
      intro A' B' hm hV'
      rw [hmin]
      exact Nat.sInf_le ⟨A', B', hm, hV', rfl⟩
    have hsepAB := hsep hAB
    have hA_ne_G : A ≠ G := by
      intro hAG
      apply hax2 hAB hAB hAB
      simp [union_self, hAG]
    have hEB_ne : B.edgeSet.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hEB
      apply hA_ne_G
      have hEA : A.edgeSet = G.edgeSet := by
        simpa [hEB] using hsepAB.edgeSet_union
      exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq hsepAB.left_le le_rfl hVA hEA
    obtain ⟨e, heB⟩ := hEB_ne
    have heG : e ∈ G.edgeSet := hsepAB.right_le.edgeSet_subset heB
    have hends_sub : G.ends e ⊆ (A ∩ B).vertexSet := by
      intro v hv
      exact ⟨hVA.symm ▸ G.vertex_mem_of_inc hv,
        B.vertex_mem_of_inc ((inc_iff_of_le hsepAB.right_le heB).2 hv)⟩
    have hsize : edgeSize G e < θ :=
      (Set.ncard_le_ncard hends_sub (A ∩ B).vertexSet_finite).trans_lt (hord hAB)
    let Ke := edgeHypergraph G e
    have hsep' : G.IsSeparation (A ∪ Ke) (B.deleteEdges {e}) := by
      have h1 : A ∪ Ke ≤ G := union_le hsepAB.left_le (edgeHypergraph_le heG)
      have h2 : B.deleteEdges {e} ≤ G := (deleteEdges_le B {e}).trans hsepAB.right_le
      rw [isSeparation_iff_of_le h1 h2]
      refine ⟨?_, ?_, ?_⟩
      · have hVK : Ke.vertexSet ⊆ G.vertexSet := (edgeHypergraph_le heG).vertexSet_subset
        change (A.vertexSet ∪ Ke.vertexSet) ∪ B.vertexSet = G.vertexSet
        rw [hVA, Set.union_eq_left.2 hVK, Set.union_eq_left.2 hsepAB.right_le.vertexSet_subset]
      · ext f
        simp only [union_edgeSet, Ke, edgeHypergraph, deleteEdges, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_sdiff]
        constructor
        · rintro ((hf | rfl) | ⟨hf, _⟩)
          · exact hsepAB.left_le.edgeSet_subset hf
          · exact heG
          · exact hsepAB.right_le.edgeSet_subset hf
        · intro hfG
          by_cases hfe : f = e
          · exact Or.inl (Or.inr hfe)
          · have hfAB : f ∈ A.edgeSet ∪ B.edgeSet := by rwa [hsepAB.edgeSet_union]
            rcases hfAB with hfA | hfB
            · exact Or.inl (Or.inl hfA)
            · exact Or.inr ⟨hfB, hfe⟩
      · ext f
        change f ∈ (A.edgeSet ∪ {e}) ∩ (B.edgeSet \ {e}) ↔ f ∈ (∅ : Set β)
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hfA | rfl, hfB, hne⟩
        · exact hsepAB.notMem_edgeSet_right hfA hfB
        · exact hne rfl
    have hVA' : (A ∪ Ke).vertexSet = G.vertexSet := by
      have hVK : Ke.vertexSet ⊆ G.vertexSet := (edgeHypergraph_le heG).vertexSet_subset
      simp [union_vertexSet, hVA, Set.union_eq_left.2 hVK]
    have hord' : separationOrder (A ∪ Ke) (B.deleteEdges {e}) < θ := by
      have : ((A ∪ Ke) ∩ B.deleteEdges {e}).vertexSet = (A ∩ B).vertexSet := by
        simp [inter_vertexSet, deleteEdges, hVA', hVA]
      rw [separationOrder, this]
      exact hord hAB
    have hnot_mem : (A ∪ Ke, B.deleteEdges {e}) ∉ 𝒯 := by
      intro hm
      have hle := hle_min (A ∪ Ke) (B.deleteEdges {e}) hm hVA'
      have hlt : (B.deleteEdges {e}).edgeSet.ncard < B.edgeSet.ncard :=
        Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.2 heB) B.edgeSet_finite
      omega
    have hmem_swap : (B.deleteEdges {e}, A ∪ Ke) ∈ 𝒯 :=
      (hax1 hsep' hord').resolve_left hnot_mem
    have hKe_mem : (Ke, G.deleteEdges {e}) ∈ 𝒯 := hKe e heG hsize
    apply hax2 hAB hmem_swap hKe_mem
    rw [union_assoc, union_comm (B.deleteEdges {e}) Ke, ← union_assoc, hsep'.union_eq]
theorem IsTangle.exists_isExtreme {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A₀ B₀ : Hypergraph α β} (h₀ : (A₀, B₀) ∈ 𝒯) :
    ∃ A B, IsExtreme 𝒯 A B ∧ A₀ ≤ A ∧ B ≤ B₀ := by
  let score (A B : Hypergraph α β) : ℕ :=
    A.vertexSet.ncard + A.edgeSet.ncard +
      (G.vertexSet.ncard - B.vertexSet.ncard) + (G.edgeSet.ncard - B.edgeSet.ncard)
  let S : Set ℕ := {n : ℕ | ∃ A B, (A, B) ∈ 𝒯 ∧ A₀ ≤ A ∧ B ≤ B₀ ∧ score A B = n}
  have hSne : S.Nonempty := ⟨score A₀ B₀, A₀, B₀, h₀, le_rfl, le_rfl, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨2 * (G.vertexSet.ncard + G.edgeSet.ncard), ?_⟩
    rintro n ⟨A, B, hAB, -, -, rfl⟩
    have hV : A.vertexSet.ncard ≤ G.vertexSet.ncard :=
      Set.ncard_le_ncard (h𝒯.isSeparation hAB).left_le.vertexSet_subset G.vertexSet_finite
    have hE : A.edgeSet.ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard (h𝒯.isSeparation hAB).left_le.edgeSet_subset G.edgeSet_finite
    dsimp [score]
    omega
  obtain ⟨A, B, hAB, hA₀, hB₀, hmax⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨A, B, ⟨hAB, ?_⟩, hA₀, hB₀⟩
  intro A' B' hA'B' hAA' hB'B
  have hle_score : score A' B' ≤ score A B := by
    rw [hmax]
    exact le_csSup hSbdd ⟨A', B', hA'B', hA₀.trans hAA', hB'B.trans hB₀, rfl⟩
  have hAV : A.vertexSet.ncard ≤ A'.vertexSet.ncard :=
    Set.ncard_le_ncard hAA'.vertexSet_subset A'.vertexSet_finite
  have hAE : A.edgeSet.ncard ≤ A'.edgeSet.ncard :=
    Set.ncard_le_ncard hAA'.edgeSet_subset A'.edgeSet_finite
  have hBV : B'.vertexSet.ncard ≤ B.vertexSet.ncard :=
    Set.ncard_le_ncard hB'B.vertexSet_subset B.vertexSet_finite
  have hBE : B'.edgeSet.ncard ≤ B.edgeSet.ncard :=
    Set.ncard_le_ncard hB'B.edgeSet_subset B.edgeSet_finite
  have hBGV : B.vertexSet.ncard ≤ G.vertexSet.ncard :=
    Set.ncard_le_ncard (h𝒯.isSeparation hAB).right_le.vertexSet_subset G.vertexSet_finite
  have hBGE : B.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (h𝒯.isSeparation hAB).right_le.edgeSet_subset G.edgeSet_finite
  dsimp [score] at hle_score
  refine ⟨(eq_of_le_of_ncard_eq hAA' (by omega) (by omega)).symm,
    eq_of_le_of_ncard_eq hB'B (by omega) (by omega)⟩
theorem theorem_2_8_order {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B : Hypergraph α β} (hext : IsExtreme 𝒯 A B) :
    separationOrder A B = θ - 1 := by
  have hAB := hext.1
  have hsep := h𝒯.isSeparation hAB
  have hord := h𝒯.order_lt hAB
  have hVA_ne := h𝒯.axiom3 hAB
  obtain ⟨v, hvG, hv_notA⟩ := Set.exists_of_ssubset
    (ssubset_of_subset_of_ne hsep.left_le.vertexSet_subset hVA_ne)
  have hvB : v ∈ B.vertexSet :=
    (hsep.vertexSet_union.symm ▸ hvG).resolve_left hv_notA
  let Kv : Hypergraph α β := vertexHypergraph v
  have hKv_le_B : Kv ≤ B := vertexHypergraph_le hvB
  have hKv_le_G : Kv ≤ G := vertexHypergraph_le hvG
  have hsep' : G.IsSeparation (A ∪ Kv) B := by
    rw [isSeparation_iff_of_le (union_le hsep.left_le hKv_le_G) hsep.right_le]
    refine ⟨?_, ?_, ?_⟩
    · change (A.vertexSet ∪ {v}) ∪ B.vertexSet = G.vertexSet
      rw [Set.union_assoc, Set.singleton_union, Set.insert_eq_of_mem hvB, hsep.vertexSet_union]
    · simp [union_edgeSet, Kv, vertexHypergraph, hsep.edgeSet_union]
    · simpa [union_edgeSet, Kv, vertexHypergraph] using hsep.edgeSet_inter_eq
  have hAK_not : (A ∪ Kv, B) ∉ 𝒯 := by
    intro hm
    have hAK_eq := (hext.2 hm (le_union_left hsep.left_le hKv_le_G) le_rfl).1
    have hvA : v ∈ A.vertexSet := by
      rw [← hAK_eq]
      exact Or.inr (Set.mem_singleton v)
    exact hv_notA hvA
  have hBAK_not : (B, A ∪ Kv) ∉ 𝒯 := by
    intro hm
    apply h𝒯.axiom2 hAB hAB hm
    rw [union_self, hsep.union_eq]
  have hord_ge : θ ≤ separationOrder (A ∪ Kv) B := by
    by_contra! hlt
    rcases h𝒯.axiom1 hsep' hlt with h | h
    · exact hAK_not h
    · exact hBAK_not h
  have hset_eq : ((A ∪ Kv) ∩ B).vertexSet = insert v (A ∩ B).vertexSet := by
    ext x
    simp only [inter_vertexSet, union_vertexSet, Kv, vertexHypergraph, Set.mem_inter_iff,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨hxA | rfl, hxB⟩
      · exact Or.inr ⟨hxA, hxB⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hxA, hxB⟩)
      · exact ⟨Or.inr rfl, hvB⟩
      · exact ⟨Or.inl hxA, hxB⟩
  have hv_notAB : v ∉ (A ∩ B).vertexSet := fun h ↦ hv_notA h.1
  have hcard : separationOrder (A ∪ Kv) B = separationOrder A B + 1 := by
    rw [separationOrder, hset_eq, Set.ncard_insert_of_notMem hv_notAB (A ∩ B).vertexSet_finite,
      separationOrder]
  omega
theorem theorem_2_8_separation {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B B₁ B₂ : Hypergraph α β} (hext : IsExtreme 𝒯 A B) (hB : B.IsSeparation B₁ B₂) :
    (B₁ ≤ A ∩ B ∧ B₂ = B) ∨ (B₂ ≤ A ∩ B ∧ B₁ = B) ∨
      min (A ∩ B₁).vertexSet.ncard (A ∩ B₂).vertexSet.ncard < separationOrder B₁ B₂ := by
  have hAB := hext.1
  have hsep := h𝒯.isSeparation hAB
  have hB₁_G : B₁ ≤ G := hB.left_le.trans hsep.right_le
  have hB₂_G : B₂ ≤ G := hB.right_le.trans hsep.right_le
  have hsep1 : G.IsSeparation (A ∪ B₁) B₂ := by
    rw [isSeparation_iff_of_le (union_le hsep.left_le hB₁_G) hB₂_G]
    refine ⟨?_, ?_, ?_⟩
    · rw [union_vertexSet, Set.union_assoc, hB.vertexSet_union, hsep.vertexSet_union]
    · rw [union_edgeSet, Set.union_assoc, hB.edgeSet_union, hsep.edgeSet_union]
    · ext e
      simp only [union_edgeSet, Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro (heA | heB₁) heB₂
      · exact hsep.notMem_edgeSet_right heA (hB.right_le.edgeSet_subset heB₂)
      · exact hB.notMem_edgeSet_right heB₁ heB₂
  have hsep2 : G.IsSeparation (A ∪ B₂) B₁ := by
    rw [isSeparation_iff_of_le (union_le hsep.left_le hB₂_G) hB₁_G]
    refine ⟨?_, ?_, ?_⟩
    · rw [union_vertexSet, Set.union_assoc, Set.union_comm B₂.vertexSet, hB.vertexSet_union,
        hsep.vertexSet_union]
    · rw [union_edgeSet, Set.union_assoc, Set.union_comm B₂.edgeSet, hB.edgeSet_union,
        hsep.edgeSet_union]
    · ext e
      simp only [union_edgeSet, Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro (heA | heB₂) heB₁
      · exact hsep.notMem_edgeSet_right heA (hB.left_le.edgeSet_subset heB₁)
      · exact hB.notMem_edgeSet_left heB₂ heB₁
  by_cases heq1 : A ∪ B₁ = A ∧ B₂ = B
  · left
    refine ⟨?_, heq1.2⟩
    have hB₁_A : B₁ ≤ A := heq1.1 ▸ le_union_right hsep.left_le hB₁_G
    exact (le_iff_of_le hB₁_G (inter_le hsep.left_le hsep.right_le)).2
      ⟨Set.subset_inter hB₁_A.vertexSet_subset hB.left_le.vertexSet_subset,
       Set.subset_inter hB₁_A.edgeSet_subset hB.left_le.edgeSet_subset⟩
  by_cases heq2 : A ∪ B₂ = A ∧ B₁ = B
  · right; left
    refine ⟨?_, heq2.2⟩
    have hB₂_A : B₂ ≤ A := heq2.1 ▸ le_union_right hsep.left_le hB₂_G
    exact (le_iff_of_le hB₂_G (inter_le hsep.left_le hsep.right_le)).2
      ⟨Set.subset_inter hB₂_A.vertexSet_subset hB.right_le.vertexSet_subset,
       Set.subset_inter hB₂_A.edgeSet_subset hB.right_le.edgeSet_subset⟩
  right; right
  have hnot1 : (A ∪ B₁, B₂) ∉ 𝒯 := fun hm ↦
    heq1 (hext.2 hm (le_union_left hsep.left_le hB₁_G) hB.right_le)
  have hnot2 : (A ∪ B₂, B₁) ∉ 𝒯 := fun hm ↦
    heq2 (hext.2 hm (le_union_left hsep.left_le hB₂_G) hB.left_le)
  have hnot_both : ¬ ((B₂, A ∪ B₁) ∈ 𝒯 ∧ (B₁, A ∪ B₂) ∈ 𝒯) := by
    rintro ⟨hm1, hm2⟩
    apply h𝒯.axiom2 hAB hm1 hm2
    rw [union_assoc, union_comm B₂ B₁, hB.union_eq, hsep.union_eq]
  have hord_AB : separationOrder A B = θ - 1 := theorem_2_8_order h𝒯 hext
  have h1_le : 1 ≤ θ := h𝒯.one_le
  have bound_of_not_swap : ∀ {C D : Hypergraph α β}, B.IsSeparation C D →
      G.IsSeparation (A ∪ C) D → (A ∪ C, D) ∉ 𝒯 → (D, A ∪ C) ∉ 𝒯 →
      (A ∩ C).vertexSet.ncard < separationOrder C D := by
    intro C D hCD hsepCD hnotCD hnotDC
    have hge : θ ≤ separationOrder (A ∪ C) D := by
      by_contra! hlt
      exact (h𝒯.axiom1 hsepCD hlt).elim hnotCD hnotDC
    have hsub : ((A ∪ C) ∩ D).vertexSet ⊆
        (C ∩ D).vertexSet ∪ ((A ∩ B).vertexSet \ (A ∩ C).vertexSet) := by
      intro v hv
      simp only [inter_vertexSet, union_vertexSet, Set.mem_inter_iff, Set.mem_union,
        Set.mem_sdiff] at hv ⊢
      rcases hv with ⟨hvA | hvC, hvD⟩
      · by_cases hvC : v ∈ C.vertexSet
        · exact Or.inl ⟨hvC, hvD⟩
        · exact Or.inr ⟨⟨hvA, hCD.right_le.vertexSet_subset hvD⟩, fun h ↦ hvC h.2⟩
      · exact Or.inl ⟨hvC, hvD⟩
    have hcard_union : ((A ∪ C) ∩ D).vertexSet.ncard ≤
        (C ∩ D).vertexSet.ncard + ((A ∩ B).vertexSet \ (A ∩ C).vertexSet).ncard :=
      (Set.ncard_le_ncard hsub
        ((C ∩ D).vertexSet_finite.union ((A ∩ B).vertexSet_finite.sdiff))).trans
        (Set.ncard_union_le _ _)
    have hAC_sub_AB : (A ∩ C).vertexSet ⊆ (A ∩ B).vertexSet :=
      Set.inter_subset_inter_right _ hCD.left_le.vertexSet_subset
    have hcard_diff : ((A ∩ B).vertexSet \ (A ∩ C).vertexSet).ncard =
        (A ∩ B).vertexSet.ncard - (A ∩ C).vertexSet.ncard :=
      Set.ncard_sdiff hAC_sub_AB (A ∩ C).vertexSet_finite
    have hAC_le : (A ∩ C).vertexSet.ncard ≤ (A ∩ B).vertexSet.ncard :=
      Set.ncard_le_ncard hAC_sub_AB (A ∩ B).vertexSet_finite
    rw [separationOrder] at hge hord_AB ⊢
    omega
  by_cases hm1 : (B₂, A ∪ B₁) ∈ 𝒯
  · have hm2 : (B₁, A ∪ B₂) ∉ 𝒯 := fun h ↦ hnot_both ⟨hm1, h⟩
    have hlt := bound_of_not_swap hB.symm hsep2 hnot2 hm2
    rw [separationOrder_comm] at hlt
    exact (min_le_right _ _).trans_lt hlt
  · have hlt := bound_of_not_swap hB hsep1 hnot1 hm1
    exact (min_le_left _ _).trans_lt hlt
theorem theorem_2_8_no_edge_ends_subset {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B : Hypergraph α β} (hext : IsExtreme 𝒯 A B) {e : β} (heB : e ∈ B.edgeSet) :
    ¬ B.ends e ⊆ A.vertexSet := by
  intro hsub
  have hAB := hext.1
  have hsep := h𝒯.isSeparation hAB
  let Ke := edgeHypergraph B e
  have hsepB : B.IsSeparation Ke (B.deleteEdges {e}) :=
    isSeparation_edgeHypergraph_deleteEdges heB
  have hKe_not_le : ¬ Ke ≤ A ∩ B := by
    intro hle
    have heAB : e ∈ (A ∩ B).edgeSet := hle.edgeSet_subset (Set.mem_singleton e)
    exact hsep.notMem_edgeSet_left heB heAB.1
  have hBe_not_le : ¬ B.deleteEdges {e} ≤ A ∩ B := by
    intro hle
    have hVB : B.vertexSet ⊆ A.vertexSet :=
      hle.vertexSet_subset.trans Set.inter_subset_left
    have hVA : A.vertexSet = G.vertexSet := by
      rw [← hsep.vertexSet_union, Set.union_eq_left.2 hVB]
    exact h𝒯.axiom3 hAB hVA
  rcases theorem_2_8_separation h𝒯 hext hsepB with ⟨h1, _⟩ | ⟨h2, _⟩ | hlt
  · exact hKe_not_le h1
  · exact hBe_not_le h2
  · have hord : separationOrder Ke (B.deleteEdges {e}) = (B.ends e).ncard :=
      separationOrder_edgeHypergraph_deleteEdges B e
    have h1 : (A ∩ Ke).vertexSet = B.ends e := by
      simpa [Ke, edgeHypergraph] using Set.inter_eq_right.2 hsub
    have h2 : B.ends e ⊆ (A ∩ B.deleteEdges {e}).vertexSet :=
      Set.subset_inter hsub fun _ hv ↦ B.vertex_mem_of_inc hv
    have hle2 : (B.ends e).ncard ≤ (A ∩ B.deleteEdges {e}).vertexSet.ncard :=
      Set.ncard_le_ncard h2 (A ∩ B.deleteEdges {e}).vertexSet_finite
    rw [hord, h1] at hlt
    omega
end GraphMinor.GM10
end
section
namespace GraphMinor.GM10
open SimpleGraph
variable {β : Type} {ι : Type}
theorem IsEfficient.compl {E X : Set β} {κ : Set β → ℤ}
    (hκ : IsConnectivityFunction E κ) (hX : IsEfficient E κ X) :
    IsEfficient E κ (E \ X) :=
  ⟨Set.sdiff_subset, by rw [← hκ.compl_eq hX.1]; exact hX.2⟩
theorem IsBias.notMem_self {E : Set β} {κ : Set β → ℤ} {ℬ : Set (Set β)}
    (hℬ : IsBias E κ ℬ) : E ∉ ℬ := by
  intro hE
  apply hℬ.union_ne hE hE hE
  simp
theorem IsBias.notMem_of_union_eq {E X Y : Set β} {κ : Set β → ℤ} {ℬ : Set (Set β)}
    (hℬ : IsBias E κ ℬ) (hX : X ∈ ℬ) (hY : Y ∈ ℬ) : X ∪ Y ≠ E := by
  intro hXY
  apply hℬ.union_ne hX hY hY
  rw [Set.union_assoc, Set.union_self, hXY]
theorem isTreeIncidence_iff_adj {T : SimpleGraph ι} {u v : ι} :
    IsTreeIncidence T u s(u, v) ↔ T.Adj u v := by
  simp [IsTreeIncidence, mem_incidenceSet]
theorem isTreeIncidence_symm {T : SimpleGraph ι} {u v : ι} (h : T.Adj u v) :
    IsTreeIncidence T v s(u, v) := by
  rw [Sym2.eq_swap]
  exact isTreeIncidence_iff_adj.2 h.symm
theorem isTreeIncidence_iff_exists_adj {T : SimpleGraph ι} {v : ι} {e : Sym2 ι} :
    IsTreeIncidence T v e ↔ ∃ w, T.Adj v w ∧ e = s(v, w) := by
  constructor
  · intro h
    rcases e with ⟨a, b⟩
    have hadj : T.Adj a b := T.mem_edgeSet.1 h.1
    have hmem : v ∈ s(a, b) := h.2
    rcases Sym2.mem_iff.1 hmem with rfl | rfl
    · exact ⟨b, hadj, rfl⟩
    · exact ⟨a, hadj.symm, Sym2.eq_swap⟩
  · rintro ⟨w, hadj, rfl⟩
    exact isTreeIncidence_iff_adj.2 hadj
theorem IsTernaryTree.degree_eq_one_of_isLeaf [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) {v : ι} (hv : IsLeaf T v) :
    by classical exact T.degree v = 1 := by
  classical
  rcases hT.degree_eq_one_or_three v with h1 | h3
  · exact h1
  · exfalso
    have : T.degree v ≤ 1 := hv
    omega
theorem IsTernaryTree.degree_eq_three_of_not_isLeaf [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) {v : ι} (hv : ¬ IsLeaf T v) :
    by classical exact T.degree v = 3 := by
  classical
  rcases hT.degree_eq_one_or_three v with h1 | h3
  · exact (hv h1.le).elim
  · exact h3
theorem IsTernaryTree.exists_adj_of_isLeaf [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) {v : ι} (hv : IsLeaf T v) :
    ∃! w, T.Adj v w := by
  classical
  have h1 : T.degree v = 1 := hT.degree_eq_one_of_isLeaf hv
  exact (degree_eq_one_iff_existsUnique_adj (G := T) (v := v)).1 h1
theorem IsTernaryTree.exists_three_adj_of_not_isLeaf [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) {v : ι} (hv : ¬ IsLeaf T v) :
    ∃ w₁ w₂ w₃, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      ∀ w, T.Adj v w ↔ w = w₁ ∨ w = w₂ ∨ w = w₃ := by
  classical
  have h3 : (T.neighborFinset v).card = 3 := by
    rw [card_neighborFinset_eq_degree]
    exact hT.degree_eq_three_of_not_isLeaf hv
  obtain ⟨w₁, w₂, w₃, h12, h13, h23, heq⟩ := Finset.card_eq_three.1 h3
  refine ⟨w₁, w₂, w₃, h12, h13, h23, fun w ↦ ?_⟩
  rw [← mem_neighborFinset, heq]
  simp
theorem IsTernaryTree.exists_other_two_adj [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) {v w : ι} (hv : ¬ IsLeaf T v) (hadj : T.Adj v w) :
    ∃ w₁ w₂, w ≠ w₁ ∧ w ≠ w₂ ∧ w₁ ≠ w₂ ∧
      ∀ x, T.Adj v x ↔ x = w ∨ x = w₁ ∨ x = w₂ := by
  obtain ⟨a, b, c, hab, hac, hbc, hiff⟩ := hT.exists_three_adj_of_not_isLeaf hv
  rcases (hiff w).1 hadj with rfl | rfl | rfl
  · exact ⟨b, c, hab, hac, hbc, hiff⟩
  · refine ⟨a, c, hab.symm, hbc, hac, fun x ↦ ?_⟩
    rw [hiff x]
    tauto
  · refine ⟨a, b, hac.symm, hbc.symm, hab, fun x ↦ ?_⟩
    rw [hiff x]
    tauto
theorem sym2_mk_eq_left_iff {v w₁ w₂ : ι} : s(v, w₁) = s(v, w₂) ↔ w₁ = w₂ := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
    · exact h
    · exact h2.trans h1
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩
theorem IsTernaryTree.not_isLeaf_of_isFork [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) {t : ι} {e₁ e₂ : Sym2 ι} (hf : IsFork T t e₁ e₂) :
    ¬ IsLeaf T t := by
  intro hleaf
  obtain ⟨w, _, hw_uniq⟩ := hT.exists_adj_of_isLeaf hleaf
  obtain ⟨w₁, hw₁, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf.1
  obtain ⟨w₂, hw₂, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf.2.1
  have h1 : w₁ = w := hw_uniq w₁ hw₁
  have h2 : w₂ = w := hw_uniq w₂ hw₂
  exact hf.2.2 (by rw [h1, h2])
theorem IsTreeLabelling.subset_of_inc [Fintype ι] {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β} (hα : IsTreeLabelling E κ 𝒜 T α)
    {v : ι} {e : Sym2 ι} (he : IsTreeIncidence T v e) : α v e ⊆ E :=
  (hα.isEfficient he).1
theorem IsTreeLabelling.compl_eq' [Fintype ι] {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β} (hα : IsTreeLabelling E κ 𝒜 T α)
    {u v : ι} (hadj : T.Adj u v) : α v s(u, v) = E \ α u s(u, v) := by
  rw [Sym2.eq_swap]
  exact hα.compl_eq hadj.symm
theorem theorem_3_1_proof [Fintype ι] {E : Set β} {κ : Set β → ℤ} {𝒜 ℬ : Set (Set β)}
    {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (hℬ_ext : BiasExtends E κ 𝒜 ℬ) (hα : IsTreeLabelling E κ 𝒜 T α) : False := by
  classical
  obtain ⟨hℬ, h𝒜ℬ⟩ := hℬ_ext
  have hT := hα.isTernaryTree
  have huniq_passive : ∀ {e : Sym2 ι} {v₁ v₂ : ι},
      IsPassiveIncidence T α ℬ v₁ e → IsPassiveIncidence T α ℬ v₂ e → v₁ = v₂ := by
    intro e v₁ v₂ hp₁ hp₂
    obtain ⟨w₁, hadj₁, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hp₁.1
    have hmem₂ : v₂ ∈ s(v₁, w₁) := hp₂.1.2
    rcases Sym2.mem_iff.1 hmem₂ with rfl | rfl
    · rfl
    · exfalso
      have heff : IsEfficient E κ (α v₁ s(v₁, v₂)) :=
        hα.isEfficient (isTreeIncidence_iff_adj.2 hadj₁)
      rcases hℬ.mem_or_compl_mem heff with h1 | h2
      · exact hp₁.2 h1
      · rw [← hα.compl_eq' hadj₁] at h2
        exact hp₂.2 h2
  have hex_no_passive : ∃ v : ι, ∀ e : Sym2 ι, IsTreeIncidence T v e → α v e ∈ ℬ := by
    by_contra! hall
    choose f hf using hall
    have hf_mem : ∀ v : ι, f v ∈ T.edgeFinset := fun v ↦
      T.mem_edgeFinset.2 (hf v).1.1
    let g : ι → {e // e ∈ T.edgeFinset} := fun v ↦ ⟨f v, hf_mem v⟩
    have hg_inj : Function.Injective g := by
      intro v₁ v₂ heq
      have hfeq : f v₁ = f v₂ := Subtype.ext_iff.1 heq
      exact huniq_passive (hf v₁) (hfeq ▸ hf v₂)
    have hcard_le := Fintype.card_le_of_injective g hg_inj
    rw [Fintype.card_coe] at hcard_le
    have hcard_tree : T.edgeFinset.card + 1 = Fintype.card ι := hT.isTree.card_edgeFinset
    omega
  obtain ⟨v, hv_active⟩ := hex_no_passive
  by_cases hleaf : IsLeaf T v
  · obtain ⟨w, hadj, _⟩ := hT.exists_adj_of_isLeaf hleaf
    have hinc : IsTreeIncidence T v s(v, w) := isTreeIncidence_iff_adj.2 hadj
    have hmem : α v s(v, w) ∈ ℬ := hv_active s(v, w) hinc
    rcases hα.leaf_eq_or_union_eq hinc hleaf with heq | ⟨X, hX𝒜, hunion⟩
    · rw [heq] at hmem
      exact hℬ.notMem_self hmem
    · exact hℬ.notMem_of_union_eq hmem (h𝒜ℬ hX𝒜) hunion
  · obtain ⟨w₁, w₂, w₃, h12, h13, h23, hiff⟩ := hT.exists_three_adj_of_not_isLeaf hleaf
    have hadj₁ : T.Adj v w₁ := (hiff w₁).2 (Or.inl rfl)
    have hadj₂ : T.Adj v w₂ := (hiff w₂).2 (Or.inr (Or.inl rfl))
    have hadj₃ : T.Adj v w₃ := (hiff w₃).2 (Or.inr (Or.inr rfl))
    have hinc₁ : IsTreeIncidence T v s(v, w₁) := isTreeIncidence_iff_adj.2 hadj₁
    have hinc₂ : IsTreeIncidence T v s(v, w₂) := isTreeIncidence_iff_adj.2 hadj₂
    have hinc₃ : IsTreeIncidence T v s(v, w₃) := isTreeIncidence_iff_adj.2 hadj₃
    have he12 : s(v, w₁) ≠ s(v, w₂) := sym2_mk_eq_left_iff.not.2 h12
    have he13 : s(v, w₁) ≠ s(v, w₃) := sym2_mk_eq_left_iff.not.2 h13
    have he23 : s(v, w₂) ≠ s(v, w₃) := sym2_mk_eq_left_iff.not.2 h23
    have hunion := hα.degree_three_union_eq hinc₁ hinc₂ hinc₃ he12 he13 he23
    exact hℬ.union_ne (hv_active _ hinc₁) (hv_active _ hinc₂) (hv_active _ hinc₃) hunion
open Classical in
noncomputable def incidencesFinset [Fintype ι] (T : SimpleGraph ι) : Finset (ι × Sym2 ι) :=
  Finset.univ.filter fun p ↦ IsTreeIncidence T p.1 p.2
open Classical in
noncomputable def kappaSum [Fintype ι] (κ : Set β → ℤ) (T : SimpleGraph ι)
    (α : ι → Sym2 ι → Set β) : ℤ :=
  ∑ p ∈ incidencesFinset T, κ (α p.1 p.2)
open Classical in
noncomputable def nonExactForksFinset [Fintype ι] (T : SimpleGraph ι)
    (α : ι → Sym2 ι → Set β) : Finset (ι × Sym2 ι × Sym2 ι) :=
  Finset.univ.filter fun f ↦ IsFork T f.1 f.2.1 f.2.2 ∧ ¬ IsExactFork α f.1 f.2.1 f.2.2
open Classical in
noncomputable def forkWeight [Fintype ι] (T : SimpleGraph ι) (t₀ : ι)
    (α : ι → Sym2 ι → Set β) : ℕ :=
  ∑ f ∈ nonExactForksFinset T α, 3 ^ (Fintype.card ι - T.dist t₀ f.1)
open Classical in
noncomputable def updateLabelling (E : Set β) (α : ι → Sym2 ι → Set β)
    (t t₁ : ι) (A₂ : Set β) (v : ι) (e : Sym2 ι) : Set β :=
  if v = t ∧ e = s(t, t₁) then α t s(t, t₁) \ A₂
  else if v = t₁ ∧ e = s(t, t₁) then E \ (α t s(t, t₁) \ A₂)
  else α v e
private theorem updateLabelling_self_left (E : Set β) (α : ι → Sym2 ι → Set β)
    (t t₁ : ι) (A₂ : Set β) :
    updateLabelling E α t t₁ A₂ t s(t, t₁) = α t s(t, t₁) \ A₂ := by
  classical
  simp [updateLabelling]
private theorem updateLabelling_self_right (E : Set β) (α : ι → Sym2 ι → Set β)
    {t t₁ : ι} (hne : t ≠ t₁) (A₂ : Set β) :
    updateLabelling E α t t₁ A₂ t₁ s(t, t₁) = E \ (α t s(t, t₁) \ A₂) := by
  classical
  simp [updateLabelling, hne.symm]
private theorem updateLabelling_eq_of_ne {E : Set β} {α : ι → Sym2 ι → Set β}
    {t t₁ : ι} {A₂ : Set β} {v : ι} {e : Sym2 ι}
    (h1 : ¬ (v = t ∧ e = s(t, t₁))) (h2 : ¬ (v = t₁ ∧ e = s(t, t₁))) :
    updateLabelling E α t t₁ A₂ v e = α v e := by
  classical
  dsimp [updateLabelling]
  rw [ite_eq_right_iff.2 fun h ↦ (h1 h).elim, ite_eq_right_iff.2 fun h ↦ (h2 h).elim]
private theorem updateLabelling_isTreeLabelling [Fintype ι] {E : Set β} {κ : Set β → ℤ}
    {𝒜 : Set (Set β)} {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (hκ : IsConnectivityFunction E κ) (hα : IsTreeLabelling E κ 𝒜 T α)
    {t t₁ t₂ : ι} (hadj₁ : T.Adj t t₁) (hadj₂ : T.Adj t t₂) (hne12 : t₁ ≠ t₂)
    (heff : IsEfficient E κ (α t s(t, t₁) \ α t s(t, t₂))) :
    IsTreeLabelling E κ 𝒜 T (updateLabelling E α t t₁ (α t s(t, t₂))) := by
  classical
  let e₁ := s(t, t₁)
  let e₂ := s(t, t₂)
  let A₁ := α t e₁
  let A₂ := α t e₂
  have hne_tt₁ : t ≠ t₁ := hadj₁.ne
  have hα_t₁_sub : α t₁ e₁ ⊆ updateLabelling E α t t₁ A₂ t₁ e₁ := by
    intro x hx
    rw [updateLabelling_self_right E α hne_tt₁ A₂]
    rw [hα.compl_eq' hadj₁] at hx
    exact ⟨hx.1, fun h ↦ hx.2 h.1⟩
  refine ⟨hα.isTernaryTree, ?_, ?_, ?_, ?_⟩
  · intro v e hinc
    by_cases h1 : v = t ∧ e = e₁
    · rcases h1 with ⟨hvt, hfe⟩
      subst hvt hfe
      rw [updateLabelling_self_left]
      exact heff
    by_cases h2 : v = t₁ ∧ e = e₁
    · rcases h2 with ⟨hvt₁, hfe⟩
      subst hvt₁ hfe
      rw [updateLabelling_self_right E α hne_tt₁ A₂]
      exact heff.compl hκ
    · rw [updateLabelling_eq_of_ne h1 h2]
      exact hα.isEfficient hinc
  · intro u v hadj
    by_cases he : s(u, v) = e₁
    · have hmem : u ∈ s(t, t₁) ∧ v ∈ s(t, t₁) := by
        change u ∈ e₁ ∧ v ∈ e₁
        rw [← he]
        exact ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩
      rcases Sym2.mem_iff.1 hmem.1 with h1 | h1 <;>
        rcases Sym2.mem_iff.1 hmem.2 with h2 | h2
      · subst h1 h2; exact (hadj.ne rfl).elim
      · subst h1 h2
        rw [updateLabelling_self_left, updateLabelling_self_right E α hne_tt₁ A₂,
          Set.sdiff_sdiff_cancel_left heff.1]
      · subst h1 h2
        rw [he, updateLabelling_self_left, updateLabelling_self_right E α hne_tt₁ A₂]
      · subst h1 h2; exact (hadj.ne rfl).elim
    · rw [updateLabelling_eq_of_ne (fun h ↦ he h.2) (fun h ↦ he h.2),
        updateLabelling_eq_of_ne (fun h ↦ he h.2) (fun h ↦ he h.2)]
      exact hα.compl_eq hadj
  · intro v e hinc hleaf
    have ht_not_leaf : ¬ IsLeaf T t :=
      hα.isTernaryTree.not_isLeaf_of_isFork
        ⟨isTreeIncidence_iff_adj.2 hadj₁, isTreeIncidence_iff_adj.2 hadj₂,
         sym2_mk_eq_left_iff.not.2 hne12⟩
    have hvt : v ≠ t := by rintro rfl; exact ht_not_leaf hleaf
    by_cases h2 : v = t₁ ∧ e = e₁
    · rcases h2 with ⟨hvt₁, hfe⟩
      subst hvt₁ hfe
      rcases hα.leaf_eq_or_union_eq hinc hleaf with heq | ⟨X, hX, hunion⟩
      · left
        refine Set.Subset.antisymm ?_ ?_
        · rw [updateLabelling_self_right E α hne_tt₁ A₂]; exact Set.sdiff_subset
        · have hsub := hα_t₁_sub
          rwa [heq] at hsub
      · right
        refine ⟨X, hX, Set.Subset.antisymm ?_ ?_⟩
        · refine Set.union_subset ?_ (hunion ▸ Set.subset_union_right)
          rw [updateLabelling_self_right E α hne_tt₁ A₂]; exact Set.sdiff_subset
        · have hsub := Set.union_subset_union_left X hα_t₁_sub
          rwa [hunion] at hsub
    · rw [updateLabelling_eq_of_ne (fun h ↦ hvt h.1) h2]
      exact hα.leaf_eq_or_union_eq hinc hleaf
  · intro v f₁ f₂ f₃ hf₁ hf₂ hf₃ h12 h13 h23
    have hsub_all : ∀ f, IsTreeIncidence T v f → updateLabelling E α t t₁ A₂ v f ⊆ E := by
      intro f hf
      by_cases a : v = t ∧ f = e₁
      · rcases a with ⟨hvt, hfe⟩; subst hvt hfe; rw [updateLabelling_self_left]; exact heff.1
      by_cases b : v = t₁ ∧ f = e₁
      · rcases b with ⟨hvt₁, hfe⟩; subst hvt₁ hfe
        rw [updateLabelling_self_right E α hne_tt₁ A₂]; exact Set.sdiff_subset
      · rw [updateLabelling_eq_of_ne a b]; exact hα.subset_of_inc hf
    refine Set.Subset.antisymm
      (Set.union_subset (Set.union_subset (hsub_all f₁ hf₁) (hsub_all f₂ hf₂)) (hsub_all f₃ hf₃))
      ?_
    intro x hx
    rw [← hα.degree_three_union_eq hf₁ hf₂ hf₃ h12 h13 h23] at hx
    by_cases hvt : v = t
    · subst hvt
      have ht_not_leaf : ¬ IsLeaf T v :=
        hα.isTernaryTree.not_isLeaf_of_isFork ⟨hf₁, hf₂, h12⟩
      have he₂_mem : e₂ = f₁ ∨ e₂ = f₂ ∨ e₂ = f₃ := by
        by_contra! hnot
        have hinc_e₂ : e₂ ∈ T.incidenceFinset v :=
          (T.mem_incidenceFinset v _).2 (isTreeIncidence_iff_adj.2 hadj₂)
        have hinc_f₁ : f₁ ∈ T.incidenceFinset v := (T.mem_incidenceFinset v _).2 hf₁
        have hinc_f₂ : f₂ ∈ T.incidenceFinset v := (T.mem_incidenceFinset v _).2 hf₂
        have hinc_f₃ : f₃ ∈ T.incidenceFinset v := (T.mem_incidenceFinset v _).2 hf₃
        have hcard3 : (T.incidenceFinset v).card = 3 := by
          rw [card_incidenceFinset_eq_degree]
          exact hα.isTernaryTree.degree_eq_three_of_not_isLeaf ht_not_leaf
        have hsub4 : ({e₂, f₁, f₂, f₃} : Finset (Sym2 ι)) ⊆ T.incidenceFinset v := by
          intro g hg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({e₂, f₁, f₂, f₃} : Finset (Sym2 ι)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;>
            simp [hnot.1, hnot.2.1, hnot.2.2, h12, h13, h23]
        have := Finset.card_le_card hsub4
        omega
      have hsub_at_t : ∀ f, α v f ⊆ updateLabelling E α v t₁ A₂ v f ∪ A₂ := by
        intro f y hy
        by_cases hfe : f = e₁
        · subst hfe
          rw [updateLabelling_self_left]
          by_cases hy2 : y ∈ A₂
          · exact Or.inr hy2
          · exact Or.inl ⟨hy, hy2⟩
        · rw [updateLabelling_eq_of_ne (fun h ↦ hfe h.2) (fun h ↦ hfe h.2)]
          exact Or.inl hy
      have hA₂_in : A₂ ⊆
          updateLabelling E α v t₁ A₂ v f₁ ∪
          updateLabelling E α v t₁ A₂ v f₂ ∪
          updateLabelling E α v t₁ A₂ v f₃ := by
        have he₂_ne_e₁ : e₂ ≠ e₁ := sym2_mk_eq_left_iff.not.2 hne12.symm
        have hα'_e₂ : updateLabelling E α v t₁ A₂ v e₂ = A₂ :=
          updateLabelling_eq_of_ne (fun h ↦ he₂_ne_e₁ h.2) (fun h ↦ he₂_ne_e₁ h.2)
        rcases he₂_mem with rfl | rfl | rfl
        · rw [hα'_e₂]; exact Set.subset_union_of_subset_left Set.subset_union_left _
        · rw [hα'_e₂]; exact Set.subset_union_of_subset_left Set.subset_union_right _
        · rw [hα'_e₂]; exact Set.subset_union_right
      rcases hx with (hx | hx) | hx
      · rcases hsub_at_t f₁ hx with hx' | hx2
        · exact Or.inl (Or.inl hx')
        · exact hA₂_in hx2
      · rcases hsub_at_t f₂ hx with hx' | hx2
        · exact Or.inl (Or.inr hx')
        · exact hA₂_in hx2
      · rcases hsub_at_t f₃ hx with hx' | hx2
        · exact Or.inr hx'
        · exact hA₂_in hx2
    · have hsub_not_t : ∀ f, α v f ⊆ updateLabelling E α t t₁ A₂ v f := by
        intro f
        by_cases h2 : v = t₁ ∧ f = e₁
        · rcases h2 with ⟨hvt₁, hfe⟩
          subst hvt₁ hfe
          exact hα_t₁_sub
        · rw [updateLabelling_eq_of_ne (fun h ↦ hvt h.1) h2]
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (hsub_not_t f₁ hx))
      · exact Or.inl (Or.inr (hsub_not_t f₂ hx))
      · exact Or.inr (hsub_not_t f₃ hx)
private theorem kappaSum_updateLabelling [Fintype ι] {E : Set β} {κ : Set β → ℤ}
    {𝒜 : Set (Set β)} {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (hκ : IsConnectivityFunction E κ) (hα : IsTreeLabelling E κ 𝒜 T α)
    {t t₁ t₂ : ι} (hadj₁ : T.Adj t t₁) (_hadj₂ : T.Adj t t₂) :
    kappaSum κ T (updateLabelling E α t t₁ (α t s(t, t₂))) - kappaSum κ T α =
      2 * (κ (α t s(t, t₁) \ α t s(t, t₂)) - κ (α t s(t, t₁))) := by
  classical
  let e₁ := s(t, t₁)
  let A₁ := α t e₁
  let A₂ := α t s(t, t₂)
  let α' := updateLabelling E α t t₁ A₂
  have hne : t ≠ t₁ := hadj₁.ne
  have hp₁ : (t, e₁) ∈ incidencesFinset T := by
    simp [incidencesFinset, e₁, isTreeIncidence_iff_adj.2 hadj₁]
  have hp₂ : (t₁, e₁) ∈ incidencesFinset T := by
    simp [incidencesFinset, e₁, isTreeIncidence_symm hadj₁]
  have hp_ne : (t, e₁) ≠ (t₁, e₁) := fun h ↦ hne (Prod.ext_iff.1 h).1
  have hsum : ∀ β_lab : ι → Sym2 ι → Set β,
      kappaSum κ T β_lab =
        κ (β_lab t e₁) + κ (β_lab t₁ e₁) +
          ∑ p ∈ (incidencesFinset T).erase (t₁, e₁) |>.erase (t, e₁), κ (β_lab p.1 p.2) := by
    intro β_lab
    unfold kappaSum
    have hp₁' : (t, e₁) ∈ (incidencesFinset T).erase (t₁, e₁) :=
      Finset.mem_erase.2 ⟨hp_ne, hp₁⟩
    rw [← Finset.add_sum_erase _ _ hp₂, ← Finset.add_sum_erase _ _ hp₁']
    dsimp only
    omega
  have hrest_eq :
      ∑ p ∈ (incidencesFinset T).erase (t₁, e₁) |>.erase (t, e₁), κ (α' p.1 p.2) =
      ∑ p ∈ (incidencesFinset T).erase (t₁, e₁) |>.erase (t, e₁), κ (α p.1 p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hne1 : p ≠ (t, e₁) := (Finset.mem_erase.1 hp).1
    have hne2 : p ≠ (t₁, e₁) := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).1
    dsimp only [α']
    rw [updateLabelling_eq_of_ne (fun h ↦ hne1 (Prod.ext h.1 h.2))
      (fun h ↦ hne2 (Prod.ext h.1 h.2))]
  have hA₁_sub : A₁ ⊆ E := hα.subset_of_inc (isTreeIncidence_iff_adj.2 hadj₁)
  have hA₁_diff_sub : A₁ \ A₂ ⊆ E := Set.sdiff_subset.trans hA₁_sub
  have hα'_t : α' t e₁ = A₁ \ A₂ := by simp [α', updateLabelling, e₁, A₁, A₂]
  have hα'_t₁ : α' t₁ e₁ = E \ (A₁ \ A₂) := by
    simp [α', updateLabelling, e₁, A₁, A₂, hne.symm]
  have hκ_α_t₁ : κ (α t₁ e₁) = κ A₁ := by
    rw [hα.compl_eq' hadj₁, ← hκ.compl_eq hA₁_sub]
  have hκ_α'_t₁ : κ (α' t₁ e₁) = κ (A₁ \ A₂) := by
    rw [hα'_t₁, ← hκ.compl_eq hA₁_diff_sub]
  change kappaSum κ T α' - kappaSum κ T α = 2 * (κ (A₁ \ A₂) - κ A₁)
  rw [hsum α', hsum α, hrest_eq, hα'_t, hκ_α'_t₁, hκ_α_t₁]
  dsimp only [A₁]
  omega
private theorem dist_lt_card_of_isTree [Fintype ι] {T : SimpleGraph ι} (hT : T.IsTree)
    (u v : ι) : T.dist u v < Fintype.card ι := by
  obtain ⟨p, hp, hp_len⟩ := (hT.connected u v).exists_path_of_dist
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  have hle : p.support.length ≤ Fintype.card ι := hp.support_nodup.length_le_card
  omega
private theorem forkWeight_updateLabelling_lt [Fintype ι] {E : Set β}
    {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β} (hT : IsTernaryTree T) (t₀ : ι)
    {t t₁ t₂ : ι} (hadj₁ : T.Adj t t₁) (hadj₂ : T.Adj t t₂) (hne12 : t₁ ≠ t₂)
    (hnon_exact : ¬ IsExactFork α t s(t, t₁) s(t, t₂))
    (hdist : T.dist t₀ t + 1 = T.dist t₀ t₁) :
    forkWeight T t₀ (updateLabelling E α t t₁ (α t s(t, t₂))) < forkWeight T t₀ α := by
  classical
  let e₁ := s(t, t₁)
  let e₂ := s(t, t₂)
  let A₂ := α t e₂
  let α' := updateLabelling E α t t₁ A₂
  have hne_tt₁ : t ≠ t₁ := hadj₁.ne
  have he12 : e₁ ≠ e₂ := sym2_mk_eq_left_iff.not.2 hne12
  have hinc₁ : IsTreeIncidence T t e₁ := isTreeIncidence_iff_adj.2 hadj₁
  have hinc₂ : IsTreeIncidence T t e₂ := isTreeIncidence_iff_adj.2 hadj₂
  let count (β_lab : ι → Sym2 ι → Set β) (v : ι) : ℕ :=
    (Finset.univ.filter fun p : Sym2 ι × Sym2 ι ↦
      IsFork T v p.1 p.2 ∧ ¬ IsExactFork β_lab v p.1 p.2).card
  have hsum_by_vert : ∀ β_lab : ι → Sym2 ι → Set β,
      forkWeight T t₀ β_lab =
        ∑ v : ι, count β_lab v * 3 ^ (Fintype.card ι - T.dist t₀ v) := by
    intro β_lab
    unfold forkWeight nonExactForksFinset
    rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [count]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcount_other : ∀ v : ι, v ≠ t → v ≠ t₁ → count α' v = count α v := by
    intro v hvt hvt₁
    dsimp [count]
    congr 1
    ext ⟨f₁, f₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : α' v f₁ = α v f₁ :=
      updateLabelling_eq_of_ne (fun h ↦ hvt h.1) (fun h ↦ hvt₁ h.1)
    have h2 : α' v f₂ = α v f₂ :=
      updateLabelling_eq_of_ne (fun h ↦ hvt h.1) (fun h ↦ hvt₁ h.1)
    simp [IsExactFork, h1, h2]
  have hcount_t : count α' t + 2 ≤ count α t := by
    let S' := Finset.univ.filter fun p : Sym2 ι × Sym2 ι ↦
      IsFork T t p.1 p.2 ∧ ¬ IsExactFork α' t p.1 p.2
    let S := Finset.univ.filter fun p : Sym2 ι × Sym2 ι ↦
      IsFork T t p.1 p.2 ∧ ¬ IsExactFork α t p.1 p.2
    have hsub_at_t : ∀ f, α' t f ⊆ α t f := by
      intro f
      by_cases hfe : f = e₁
      · subst hfe
        have : α' t e₁ = α t e₁ \ A₂ := by simp [α', updateLabelling, e₁, A₂]
        rw [this]
        exact Set.sdiff_subset
      · dsimp only [α']
        rw [updateLabelling_eq_of_ne (fun h ↦ hfe h.2) (fun h ↦ hfe h.2)]
    have hS'_sub : S' ⊆ S := by
      intro ⟨f₁, f₂⟩ hp
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨hp.1, fun hex ↦ hp.2 ?_⟩
      exact Set.Subset.antisymm
        ((Set.inter_subset_inter (hsub_at_t f₁) (hsub_at_t f₂)).trans hex.subset)
        (Set.empty_subset _)
    have hp12_S : (e₁, e₂) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hinc₁, hinc₂, he12⟩, hnon_exact⟩
    have hp21_S : (e₂, e₁) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hinc₂, hinc₁, he12.symm⟩, ?_⟩
      simpa [IsExactFork, Set.inter_comm] using hnon_exact
    have hα'_t_e₁ : α' t e₁ = α t e₁ \ A₂ := by simp [α', updateLabelling, e₁, A₂]
    have hα'_t_e₂ : α' t e₂ = A₂ :=
      updateLabelling_eq_of_ne (fun h ↦ he12.symm h.2) (fun h ↦ he12.symm h.2)
    have hp12_not_S' : (e₁, e₂) ∉ S' := by
      intro hm
      apply (Finset.mem_filter.1 hm).2.2
      simp [IsExactFork, hα'_t_e₁, hα'_t_e₂]
    have hp21_not_S' : (e₂, e₁) ∉ S' := by
      intro hm
      apply (Finset.mem_filter.1 hm).2.2
      simp [IsExactFork, hα'_t_e₁, hα'_t_e₂]
    have hins : Insert.insert (e₁, e₂) (Insert.insert (e₂, e₁) S') ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert] at hp
      rcases hp with rfl | rfl | hp
      · exact hp12_S
      · exact hp21_S
      · exact hS'_sub hp
    have hne_pair : (e₁, e₂) ≠ (e₂, e₁) := fun h ↦ he12 (Prod.ext_iff.1 h).1
    have hcard_ins :
        (Insert.insert (e₁, e₂) (Insert.insert (e₂, e₁) S')).card = S'.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_pair, hp12_not_S']),
        Finset.card_insert_of_notMem hp21_not_S']
    have := Finset.card_le_card hins
    change S'.card + 2 ≤ S.card
    omega
  have hcount_t₁ : count α' t₁ ≤ count α t₁ + 4 := by
    let S' := Finset.univ.filter fun p : Sym2 ι × Sym2 ι ↦
      IsFork T t₁ p.1 p.2 ∧ ¬ IsExactFork α' t₁ p.1 p.2
    let S := Finset.univ.filter fun p : Sym2 ι × Sym2 ι ↦
      IsFork T t₁ p.1 p.2 ∧ ¬ IsExactFork α t₁ p.1 p.2
    by_cases hleaf₁ : IsLeaf T t₁
    · have hS'_empty : S' = ∅ := by
        ext ⟨f₁, f₂⟩
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hf
        exact (hT.not_isLeaf_of_isFork hf hleaf₁).elim
      change S'.card ≤ S.card + 4
      rw [hS'_empty]
      simp
    · obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hiff⟩ := hT.exists_other_two_adj hleaf₁ hadj₁.symm
      let g₁ := s(t₁, w₁)
      let g₂ := s(t₁, w₂)
      let P : Finset (Sym2 ι × Sym2 ι) := {(e₁, g₁), (g₁, e₁), (e₁, g₂), (g₂, e₁)}
      have hP_card : P.card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
      have hS'_sub_SP : S' ⊆ S ∪ P := by
        intro ⟨f₁, f₂⟩ hp
        simp only [S', S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hf_cases : ∀ f, IsTreeIncidence T t₁ f → f = e₁ ∨ f = g₁ ∨ f = g₂ := by
          intro f hf
          obtain ⟨w, hadj_w, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf
          rcases (hiff w).1 hadj_w with rfl | rfl | rfl
          · exact Or.inl Sym2.eq_swap
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        by_cases hfe : f₁ = e₁ ∨ f₂ = e₁
        · right
          rcases hfe with rfl | rfl
          · rcases hf_cases f₂ hp.1.2.1 with rfl | rfl | rfl
            · exact (hp.1.2.2 rfl).elim
            · simp [P]
            · simp [P]
          · rcases hf_cases f₁ hp.1.1 with rfl | rfl | rfl
            · exact (hp.1.2.2 rfl).elim
            · simp [P]
            · simp [P]
        · left
          have h1 : α' t₁ f₁ = α t₁ f₁ :=
            updateLabelling_eq_of_ne (fun h ↦ hfe (Or.inl h.2)) (fun h ↦ hfe (Or.inl h.2))
          have h2 : α' t₁ f₂ = α t₁ f₂ :=
            updateLabelling_eq_of_ne (fun h ↦ hfe (Or.inr h.2)) (fun h ↦ hfe (Or.inr h.2))
          refine ⟨hp.1, ?_⟩
          simpa [IsExactFork, h1, h2] using hp.2
      have hle := (Finset.card_le_card hS'_sub_SP).trans (Finset.card_union_le S P)
      change S'.card ≤ S.card + 4
      omega
  let term (β_lab : ι → Sym2 ι → Set β) (v : ι) : ℕ :=
    count β_lab v * 3 ^ (Fintype.card ι - T.dist t₀ v)
  have hsum_split : ∀ β_lab : ι → Sym2 ι → Set β,
      forkWeight T t₀ β_lab =
        term β_lab t + term β_lab t₁ +
          ∑ v ∈ (Finset.univ.erase t₁).erase t, term β_lab v := by
    intro β_lab
    rw [hsum_by_vert β_lab]
    have ht₁_mem : t₁ ∈ (Finset.univ : Finset ι) := Finset.mem_univ t₁
    have ht_mem : t ∈ (Finset.univ : Finset ι).erase t₁ :=
      Finset.mem_erase.2 ⟨hne_tt₁, Finset.mem_univ t⟩
    rw [← Finset.add_sum_erase _ _ ht₁_mem, ← Finset.add_sum_erase _ _ ht_mem]
    dsimp only [term]
    omega
  have hrest_eq :
      ∑ v ∈ (Finset.univ.erase t₁).erase t, term α' v =
      ∑ v ∈ (Finset.univ.erase t₁).erase t, term α v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvt : v ≠ t := (Finset.mem_erase.1 hv).1
    have hvt₁ : v ≠ t₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
    dsimp only [term]
    rw [hcount_other v hvt hvt₁]
  change forkWeight T t₀ α' < forkWeight T t₀ α
  rw [hsum_split α', hsum_split α, hrest_eq]
  have hd_lt : T.dist t₀ t₁ < Fintype.card ι := dist_lt_card_of_isTree hT.isTree t₀ t₁
  have hexp : Fintype.card ι - T.dist t₀ t = (Fintype.card ι - T.dist t₀ t₁) + 1 := by omega
  let w := 3 ^ (Fintype.card ι - T.dist t₀ t₁)
  have hw_pos : 0 < w := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hw_eq : 3 ^ (Fintype.card ι - T.dist t₀ t) = 3 * w := by
    change 3 ^ (Fintype.card ι - T.dist t₀ t) = 3 * 3 ^ (Fintype.card ι - T.dist t₀ t₁)
    rw [hexp, pow_succ, Nat.mul_comm]
  dsimp only [term]
  rw [hw_eq]
  change count α' t * (3 * w) + count α' t₁ * w + _ <
    count α t * (3 * w) + count α t₁ * w + _
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul]
  have hlin : count α' t * 3 + count α' t₁ < count α t * 3 + count α t₁ := by omega
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlin hw_pos) _
theorem theorem_3_2_proof [Fintype ι] {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    {T : SimpleGraph ι} {α₀ : ι → Sym2 ι → Set β}
    (hE : E.Finite) (hκ : IsConnectivityFunction E κ) (hα₀ : IsTreeLabelling E κ 𝒜 T α₀) :
    ∃ α, IsExactTreeLabelling E κ 𝒜 T α := by
  classical
  have hT := hα₀.isTernaryTree
  obtain ⟨t₀⟩ := hT.isTree.connected.nonempty
  let S₁ : Set (ι → Sym2 ι → Set β) := {α | IsTreeLabelling E κ 𝒜 T α}
  have hS₁_ne : S₁.Nonempty := ⟨α₀, hα₀⟩
  have hS₁_img_fin : (kappaSum κ T '' S₁).Finite := by
    let F : Finset (ι × Sym2 ι) := incidencesFinset T
    let subFin : Set (Set β) := {X | X ⊆ E}
    have hsubFin : subFin.Finite := hE.finite_subsets
    have hmapFin : {f : F → Set β | ∀ p, f p ∈ subFin}.Finite :=
      Set.Finite.pi' fun _ ↦ hsubFin
    have himg_sub : kappaSum κ T '' S₁ ⊆
        (fun f : F → Set β ↦ ∑ p : F, κ (f p)) '' {f : F → Set β | ∀ p, f p ∈ subFin} := by
      rintro _ ⟨α, hα, rfl⟩
      refine ⟨fun p ↦ α p.1.1 p.1.2, fun p ↦ ?_, ?_⟩
      · have hp : IsTreeIncidence T p.1.1 p.1.2 := (Finset.mem_filter.1 p.2).2
        exact hα.subset_of_inc hp
      · exact Finset.sum_attach F fun p ↦ κ (α p.1 p.2)
    exact (hmapFin.image _).subset himg_sub
  obtain ⟨α₁, hα₁_mem, hα₁_min⟩ :=
    Set.Finite.exists_minimalFor' (kappaSum κ T) S₁ hS₁_img_fin hS₁_ne
  let S₂ : Set (ι → Sym2 ι → Set β) :=
    {α | IsTreeLabelling E κ 𝒜 T α ∧ kappaSum κ T α = kappaSum κ T α₁}
  have hS₂_ne : S₂.Nonempty := ⟨α₁, hα₁_mem, rfl⟩
  have hS₂_img_fin : (forkWeight T t₀ '' S₂).Finite := by
    let P := (Finset.univ : Finset (ι × Sym2 ι × Sym2 ι)).powerset
    have himg_sub : forkWeight T t₀ '' S₂ ⊆
        (fun s : Finset (ι × Sym2 ι × Sym2 ι) ↦
          ∑ f ∈ s, 3 ^ (Fintype.card ι - T.dist t₀ f.1)) '' (P : Set _) := by
      rintro _ ⟨α, _, rfl⟩
      exact ⟨nonExactForksFinset T α, Finset.mem_powerset.2 (Finset.subset_univ _), rfl⟩
    exact (P.finite_toSet.image _).subset himg_sub
  obtain ⟨α, ⟨hα_tree, hα_ksum⟩, hα_min⟩ :=
    Set.Finite.exists_minimalFor' (forkWeight T t₀) S₂ hS₂_img_fin hS₂_ne
  have hα_kmin : ∀ α', IsTreeLabelling E κ 𝒜 T α' → kappaSum κ T α ≤ kappaSum κ T α' := by
    intro α' hα'
    rw [hα_ksum]
    exact not_lt.1 fun hlt ↦ not_lt_of_ge (hα₁_min hα' hlt.le) hlt
  refine ⟨α, hα_tree, ?_⟩
  intro t e₁ e₂ hfork
  by_contra hnon_exact
  obtain ⟨t₁, hadj₁, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hfork.1
  obtain ⟨t₂, hadj₂, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hfork.2.1
  have hne12 : t₁ ≠ t₂ := fun h ↦ hfork.2.2 (by rw [h])
  have hclaim : ∀ {a b : ι}, T.Adj t a → T.Adj t b → a ≠ b →
      κ (α t s(t, a)) ≤ κ (α t s(t, a) \ α t s(t, b)) := by
    intro a b ha hb hab
    have hA_eff : IsEfficient E κ (α t s(t, a)) :=
      hα_tree.isEfficient (isTreeIncidence_iff_adj.2 ha)
    by_cases hk_le : κ (α t s(t, a) \ α t s(t, b)) ≤ 0
    · have heff' : IsEfficient E κ (α t s(t, a) \ α t s(t, b)) :=
        ⟨Set.sdiff_subset.trans hA_eff.1, hk_le⟩
      have htree' := updateLabelling_isTreeLabelling hκ hα_tree ha hb hab heff'
      have hle_sum := hα_kmin _ htree'
      have hdiff_sum := kappaSum_updateLabelling hκ hα_tree ha hb
      omega
    · have := hA_eff.2
      omega
  have hle1 : κ (α t s(t, t₁)) ≤ κ (α t s(t, t₁) \ α t s(t, t₂)) := hclaim hadj₁ hadj₂ hne12
  have hle2 : κ (α t s(t, t₂)) ≤ κ (α t s(t, t₂) \ α t s(t, t₁)) := hclaim hadj₂ hadj₁ hne12.symm
  have hA₁_sub : α t s(t, t₁) ⊆ E := hα_tree.subset_of_inc (isTreeIncidence_iff_adj.2 hadj₁)
  have hA₂_sub : α t s(t, t₂) ⊆ E := hα_tree.subset_of_inc (isTreeIncidence_iff_adj.2 hadj₂)
  have hsubmod := hκ.submodular hA₁_sub (Set.sdiff_subset (s := E) (t := α t s(t, t₂)))
  have hinter_eq : α t s(t, t₁) ∩ (E \ α t s(t, t₂)) = α t s(t, t₁) \ α t s(t, t₂) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hx1, _, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hA₁_sub hx1, hx2⟩⟩
  have hunion_compl_eq :
      E \ (α t s(t, t₁) ∪ (E \ α t s(t, t₂))) = α t s(t, t₂) \ α t s(t, t₁) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, not_or, not_and, not_not]
    exact ⟨fun ⟨hxE, hx1, hx2⟩ ↦ ⟨hx2 hxE, hx1⟩,
      fun ⟨hx2, hx1⟩ ↦ ⟨hA₂_sub hx2, hx1, fun _ ↦ hx2⟩⟩
  have hκ_union :
      κ (α t s(t, t₁) ∪ (E \ α t s(t, t₂))) = κ (α t s(t, t₂) \ α t s(t, t₁)) := by
    rw [hκ.compl_eq (Set.union_subset hA₁_sub Set.sdiff_subset), hunion_compl_eq]
  have hκ_compl2 : κ (E \ α t s(t, t₂)) = κ (α t s(t, t₂)) := (hκ.compl_eq hA₂_sub).symm
  rw [hinter_eq, hκ_union, hκ_compl2] at hsubmod
  have heq1 : κ (α t s(t, t₁) \ α t s(t, t₂)) = κ (α t s(t, t₁)) := by omega
  have heq2 : κ (α t s(t, t₂) \ α t s(t, t₁)) = κ (α t s(t, t₂)) := by omega
  have hdist_or : T.dist t₀ t + 1 = T.dist t₀ t₁ ∨ T.dist t₀ t + 1 = T.dist t₀ t₂ := by
    rcases hT.isTree.dist_eq_dist_add_one_of_adj t₀ hadj₁ with hd1 | hd1
    · rcases hT.isTree.dist_eq_dist_add_one_of_adj t₀ hadj₂ with hd2 | hd2
      · exfalso
        obtain ⟨p, hp, hp_len⟩ := (hT.isTree.connected t₀ t).exists_path_of_dist
        obtain ⟨q₁, hq₁, hq₁_len⟩ := (hT.isTree.connected t₀ t₁).exists_path_of_dist
        obtain ⟨q₂, hq₂, hq₂_len⟩ := (hT.isTree.connected t₀ t₂).exists_path_of_dist
        have ht_not_q₁ : t ∉ q₁.support := by
          intro ht
          have := congrArg Walk.length (hT.isTree.isAcyclic.path_concat hp hq₁ hadj₁ ht)
          rw [Walk.length_concat, hp_len, hq₁_len] at this
          omega
        have ht_not_q₂ : t ∉ q₂.support := by
          intro ht
          have := congrArg Walk.length (hT.isTree.isAcyclic.path_concat hp hq₂ hadj₂ ht)
          rw [Walk.length_concat, hp_len, hq₂_len] at this
          omega
        have ht₁_p : t₁ ∈ p.support :=
          hT.isTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
            hp hq₁ hadj₁ ht_not_q₁
        have ht₂_p : t₂ ∈ p.support :=
          hT.isTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
            hp hq₂ hadj₂ ht_not_q₂
        have hpen₁ : t₁ = p.penultimate :=
          hT.isTree.isAcyclic.eq_penultimate_of_adj_end hp hadj₁ ht₁_p
        have hpen₂ : t₂ = p.penultimate :=
          hT.isTree.isAcyclic.eq_penultimate_of_adj_end hp hadj₂ ht₂_p
        exact hne12 (hpen₁.trans hpen₂.symm)
      · exact Or.inr hd2.symm
    · exact Or.inl hd1.symm
  have hcontra : ∀ {a b : ι}, T.Adj t a → T.Adj t b → a ≠ b →
      ¬ IsExactFork α t s(t, a) s(t, b) →
      κ (α t s(t, a) \ α t s(t, b)) = κ (α t s(t, a)) →
      T.dist t₀ t + 1 = T.dist t₀ a → False := by
    intro a b ha hb hab hne_ex hkeq hda
    have hA_eff : IsEfficient E κ (α t s(t, a)) :=
      hα_tree.isEfficient (isTreeIncidence_iff_adj.2 ha)
    have heff' : IsEfficient E κ (α t s(t, a) \ α t s(t, b)) :=
      ⟨Set.sdiff_subset.trans hA_eff.1, hkeq.trans_le hA_eff.2⟩
    let α' := updateLabelling E α t a (α t s(t, b))
    have htree' : IsTreeLabelling E κ 𝒜 T α' :=
      updateLabelling_isTreeLabelling hκ hα_tree ha hb hab heff'
    have hksum' : kappaSum κ T α' = kappaSum κ T α₁ := by
      have hdiff : kappaSum κ T α' - kappaSum κ T α =
          2 * (κ (α t s(t, a) \ α t s(t, b)) - κ (α t s(t, a))) :=
        kappaSum_updateLabelling hκ hα_tree ha hb
      omega
    have hα'_S₂ : α' ∈ S₂ := ⟨htree', hksum'⟩
    have hfw_lt : forkWeight T t₀ α' < forkWeight T t₀ α :=
      forkWeight_updateLabelling_lt hT t₀ ha hb hab hne_ex hda
    have hfw_ge : forkWeight T t₀ α ≤ forkWeight T t₀ α' := hα_min hα'_S₂ hfw_lt.le
    omega
  rcases hdist_or with hd1 | hd2
  · exact hcontra hadj₁ hadj₂ hne12 hnon_exact heq1 hd1
  · have hnon_exact' : ¬ IsExactFork α t s(t, t₂) s(t, t₁) := by
      simpa [IsExactFork, Set.inter_comm] using hnon_exact
    exact hcontra hadj₂ hadj₁ hne12.symm hnon_exact' heq2 hd2
def treeComponent (T : SimpleGraph ι) (u : ι) (f : Sym2 ι) : Set ι :=
  {x : ι | (T.deleteEdges {f}).Reachable u x}
def leafIncidencesIn [Fintype ι] (T : SimpleGraph ι) (u : ι) (f : Sym2 ι) :
    Set (ι × Sym2 ι) :=
  {p : ι × Sym2 ι | IsTreeIncidence T p.1 p.2 ∧ IsLeaf T p.1 ∧ p.1 ∈ treeComponent T u f}
theorem reachable_deleteEdges_iff_notMem_edges {T : SimpleGraph ι} (hT : T.IsTree)
    {u w x : ι} {p : T.Walk u x} (hp : p.IsPath) :
    (T.deleteEdges {s(u, w)}).Reachable u x ↔ s(u, w) ∉ p.edges := by
  rw [reachable_deleteEdges_iff_exists_walk]
  constructor
  · rintro ⟨q, hq⟩
    classical
    have hqp : q.toPath.val = p :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u x).elim q.toPath ⟨p, hp⟩)
    intro hmem
    rw [← hqp] at hmem
    exact hq (Walk.edges_toPath_subset_edges q hmem)
  · intro hnot
    exact ⟨p, hnot⟩
theorem mem_edges_iff_mem_support_of_adj {T : SimpleGraph ι} (hT : T.IsTree)
    {u w x : ι} (hadj : T.Adj u w) {p : T.Walk u x} (hp : p.IsPath) :
    s(u, w) ∈ p.edges ↔ w ∈ p.support := by
  constructor
  · intro hmem
    rw [Sym2.eq_swap] at hmem
    exact Walk.fst_mem_support_of_mem_edges p hmem
  · intro hw
    have hwsnd : w = p.snd := hT.isAcyclic.eq_snd_of_adj_start hp hadj hw
    rw [hwsnd]
    cases p with
    | nil =>
      rw [Walk.support_nil, List.mem_singleton] at hw
      exact (hadj.ne hw.symm).elim
    | cons _ _ => simp
theorem mem_treeComponent_iff_notMem_support {T : SimpleGraph ι} (hT : T.IsTree)
    {u w x : ι} (hadj : T.Adj u w) {p : T.Walk u x} (hp : p.IsPath) :
    x ∈ treeComponent T u s(u, w) ↔ w ∉ p.support := by
  change (T.deleteEdges {s(u, w)}).Reachable u x ↔ w ∉ p.support
  rw [reachable_deleteEdges_iff_notMem_edges hT hp,
    mem_edges_iff_mem_support_of_adj hT hadj hp]
theorem notMem_treeComponent_iff {T : SimpleGraph ι} (hT : T.IsTree)
    {u w x : ι} (hadj : T.Adj u w) :
    x ∉ treeComponent T u s(u, w) ↔ x ∈ treeComponent T w s(w, u) := by
  constructor
  · intro hnot
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath u x
    have hw : w ∈ p.support := by
      by_contra hwnot
      exact hnot ((mem_treeComponent_iff_notMem_support hT hadj hp).2 hwnot)
    have hwsnd : w = p.snd := hT.isAcyclic.eq_snd_of_adj_start hp hadj hw
    cases p with
    | nil =>
      rw [Walk.support_nil, List.mem_singleton] at hw
      exact (hadj.ne hw.symm).elim
    | cons hadj' q =>
      simp only [Walk.snd_cons] at hwsnd
      subst hwsnd
      rw [Walk.cons_isPath_iff] at hp
      exact (mem_treeComponent_iff_notMem_support hT hadj.symm hp.1).2 hp.2
  · intro hx_w hx_u
    have hx_w' : (T.deleteEdges {s(u, w)}).Reachable w x := by
      simpa [treeComponent, Sym2.eq_swap] using hx_w
    have huw : (T.deleteEdges {s(u, w)}).Reachable u w := hx_u.trans hx_w'.symm
    have hp_edge : (Walk.cons hadj Walk.nil).IsPath := Walk.IsPath.nil.cons (by simp [hadj.ne])
    have hnot_edge := (reachable_deleteEdges_iff_notMem_edges hT hp_edge).1 huw
    exact hnot_edge (by simp)
theorem not_reachable_deleteEdges_iff_treeComponent {T : SimpleGraph ι} (hT : T.IsTree)
    {u w t₁ t₂ : ι} (hadj : T.Adj u w) :
    ¬ (T.deleteEdges {s(u, w)}).Reachable t₁ t₂ ↔
      (t₁ ∈ treeComponent T u s(u, w) ∧ t₂ ∈ treeComponent T w s(w, u)) ∨
      (t₁ ∈ treeComponent T w s(w, u) ∧ t₂ ∈ treeComponent T u s(u, w)) := by
  have h1 := notMem_treeComponent_iff hT hadj (x := t₁)
  have h2 := notMem_treeComponent_iff hT hadj (x := t₂)
  constructor
  · intro hnot
    by_cases ht₁ : t₁ ∈ treeComponent T u s(u, w)
    · refine Or.inl ⟨ht₁, h2.1 fun ht₂ ↦ hnot (ht₁.symm.trans ht₂)⟩
    · refine Or.inr ⟨h1.1 ht₁, ?_⟩
      by_contra ht₂
      have ht₁' : (T.deleteEdges {s(u, w)}).Reachable w t₁ := by
        simpa [treeComponent, Sym2.eq_swap] using h1.1 ht₁
      have ht₂' : (T.deleteEdges {s(u, w)}).Reachable w t₂ := by
        simpa [treeComponent, Sym2.eq_swap] using h2.1 ht₂
      exact hnot (ht₁'.symm.trans ht₂')
  · rintro (⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩) hreach
    · exact (h2.2 ht₂) (ht₁.trans hreach)
    · exact (h1.2 ht₁) (ht₂.trans hreach.symm)
theorem treeComponent_eq_singleton_of_isLeaf [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) {u w : ι} (hadj : T.Adj u w) (hleaf : IsLeaf T u) :
    treeComponent T u s(u, w) = {u} := by
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    obtain ⟨p, hp⟩ := hT.isTree.connected.exists_isPath u x
    have hw_not : w ∉ p.support := (mem_treeComponent_iff_notMem_support hT.isTree hadj hp).1 hx
    have hnot_nil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hne)
    have hadj_snd : T.Adj u p.snd := p.adj_snd hnot_nil
    obtain ⟨z, _, hz_uniq⟩ := hT.exists_adj_of_isLeaf hleaf
    have hw_eq : p.snd = w := (hz_uniq p.snd hadj_snd).trans (hz_uniq w hadj).symm
    exact hw_not (hw_eq ▸ p.snd_mem_tail_support hnot_nil |> List.mem_of_mem_tail)
  · rintro rfl
    exact Reachable.rfl
theorem treeComponent_split_of_not_isLeaf [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) {u w u₁ u₂ : ι} (hadj : T.Adj u w)
    (hw₁ : w ≠ u₁) (hw₂ : w ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hiff : ∀ x, T.Adj u x ↔ x = w ∨ x = u₁ ∨ x = u₂) :
    treeComponent T u s(u, w) =
      {u} ∪ treeComponent T u₁ s(u₁, u) ∪ treeComponent T u₂ s(u₂, u) ∧
    treeComponent T u₁ s(u₁, u) ∩ treeComponent T u₂ s(u₂, u) = ∅ ∧
    u ∉ treeComponent T u₁ s(u₁, u) ∧
    u ∉ treeComponent T u₂ s(u₂, u) := by
  have hadj₁ : T.Adj u u₁ := (hiff u₁).2 (Or.inr (Or.inl rfl))
  have hadj₂ : T.Adj u u₂ := (hiff u₂).2 (Or.inr (Or.inr rfl))
  have hmem_sub : ∀ {v : ι} (hadj_v : T.Adj u v) (hwv : w ≠ v) (x : ι),
      x ∈ treeComponent T v s(v, u) ↔
        ∃ (p : T.Walk v x), p.IsPath ∧ u ∉ p.support := by
    intro v hadj_v _ x
    obtain ⟨p, hp⟩ := hT.isTree.connected.exists_isPath v x
    rw [mem_treeComponent_iff_notMem_support hT.isTree hadj_v.symm hp]
    exact ⟨fun h ↦ ⟨p, hp, h⟩, fun ⟨q, hq, huq⟩ ↦ by
      have hqp : q = p :=
        congrArg Subtype.val ((hT.isTree.isAcyclic.subsingleton_path v x).elim ⟨q, hq⟩ ⟨p, hp⟩)
      rwa [← hqp]⟩
  have hu_not₁ : u ∉ treeComponent T u₁ s(u₁, u) := by
    rw [hmem_sub hadj₁ hw₁ u]
    rintro ⟨p, _, hu⟩
    exact hu p.end_mem_support
  have hu_not₂ : u ∉ treeComponent T u₂ s(u₂, u) := by
    rw [hmem_sub hadj₂ hw₂ u]
    rintro ⟨p, _, hu⟩
    exact hu p.end_mem_support
  have hsub₁ : treeComponent T u₁ s(u₁, u) ⊆ treeComponent T u s(u, w) := by
    intro x hx
    obtain ⟨p₁, hp₁, hu_not⟩ := (hmem_sub hadj₁ hw₁ x).1 hx
    have hp : (Walk.cons hadj₁ p₁).IsPath := (Walk.cons_isPath_iff hadj₁ p₁).2 ⟨hp₁, hu_not⟩
    rw [mem_treeComponent_iff_notMem_support hT.isTree hadj hp]
    intro hw_mem
    have hwsnd := hT.isTree.isAcyclic.eq_snd_of_adj_start hp hadj hw_mem
    simp only [Walk.snd_cons] at hwsnd
    exact hw₁ hwsnd
  have hsub₂ : treeComponent T u₂ s(u₂, u) ⊆ treeComponent T u s(u, w) := by
    intro x hx
    obtain ⟨p₂, hp₂, hu_not⟩ := (hmem_sub hadj₂ hw₂ x).1 hx
    have hp : (Walk.cons hadj₂ p₂).IsPath := (Walk.cons_isPath_iff hadj₂ p₂).2 ⟨hp₂, hu_not⟩
    rw [mem_treeComponent_iff_notMem_support hT.isTree hadj hp]
    intro hw_mem
    have hwsnd := hT.isTree.isAcyclic.eq_snd_of_adj_start hp hadj hw_mem
    simp only [Walk.snd_cons] at hwsnd
    exact hw₂ hwsnd
  have hdisj : treeComponent T u₁ s(u₁, u) ∩ treeComponent T u₂ s(u₂, u) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx₁, hx₂⟩
    obtain ⟨p₁, hp₁, hu₁⟩ := (hmem_sub hadj₁ hw₁ x).1 hx₁
    obtain ⟨p₂, hp₂, hu₂⟩ := (hmem_sub hadj₂ hw₂ x).1 hx₂
    have hpath₁ : (Walk.cons hadj₁ p₁).IsPath := (Walk.cons_isPath_iff hadj₁ p₁).2 ⟨hp₁, hu₁⟩
    have hpath₂ : (Walk.cons hadj₂ p₂).IsPath := (Walk.cons_isPath_iff hadj₂ p₂).2 ⟨hp₂, hu₂⟩
    have heq : Walk.cons hadj₁ p₁ = Walk.cons hadj₂ p₂ :=
      congrArg Subtype.val
        ((hT.isTree.isAcyclic.subsingleton_path u x).elim ⟨_, hpath₁⟩ ⟨_, hpath₂⟩)
    have hsnd := congrArg Walk.snd heq
    simp only [Walk.snd_cons] at hsnd
    exact hu12 hsnd
  refine ⟨?_, hdisj, hu_not₁, hu_not₂⟩
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_cases hxu : x = u
    · exact Or.inl (Or.inl hxu)
    · obtain ⟨p, hp⟩ := hT.isTree.connected.exists_isPath u x
      have hw_not : w ∉ p.support := (mem_treeComponent_iff_notMem_support hT.isTree hadj hp).1 hx
      cases p with
      | nil => exact (hxu rfl).elim
      | @cons _ v _ hadj_v p' =>
        obtain ⟨hp', hu_not_p'⟩ := (Walk.cons_isPath_iff hadj_v p').1 hp
        rcases (hiff v).1 hadj_v with rfl | rfl | rfl
        · exact (hw_not (List.mem_cons_of_mem u p'.start_mem_support)).elim
        · exact Or.inl (Or.inr ((hmem_sub hadj₁ hw₁ x).2 ⟨p', hp', hu_not_p'⟩))
        · exact Or.inr ((hmem_sub hadj₂ hw₂ x).2 ⟨p', hp', hu_not_p'⟩)
  · rintro ((rfl | hx₁) | hx₂)
    · exact Reachable.rfl
    · exact hsub₁ hx₁
    · exact hsub₂ hx₂
theorem exists_leaf_in_treeComponent [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) {u w : ι} (hadj : T.Adj u w) :
    ∃ t ∈ leafSet T, t ∈ treeComponent T u s(u, w) := by
  suffices ∀ n : ℕ, ∀ u w : ι, T.Adj u w → (treeComponent T u s(u, w)).ncard = n →
      ∃ t ∈ leafSet T, t ∈ treeComponent T u s(u, w) from
    this (treeComponent T u s(u, w)).ncard u w hadj rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u w hadj hcard
    by_cases hleaf : IsLeaf T u
    · exact ⟨u, hleaf, Reachable.rfl⟩
    · obtain ⟨u₁, u₂, hw₁, hw₂, hu12, hiff⟩ := hT.exists_other_two_adj hleaf hadj
      have hadj₁ : T.Adj u u₁ := (hiff u₁).2 (Or.inr (Or.inl rfl))
      obtain ⟨hcomp_eq, _, hu_not₁, _⟩ :=
        treeComponent_split_of_not_isLeaf hT hadj hw₁ hw₂ hu12 hiff
      have hsub₁ : treeComponent T u₁ s(u₁, u) ⊆ treeComponent T u s(u, w) := by
        rw [hcomp_eq]
        exact Set.subset_union_of_subset_left Set.subset_union_right _
      have hlt₁ : (treeComponent T u₁ s(u₁, u)).ncard < n := by
        rw [← hcard]
        refine Set.ncard_lt_ncard ⟨hsub₁, fun h ↦ hu_not₁ (h Reachable.rfl)⟩ (Set.toFinite _)
      obtain ⟨t, ht_leaf, ht_mem⟩ := ih _ hlt₁ u₁ u hadj₁.symm rfl
      exact ⟨t, ht_leaf, hsub₁ ht_mem⟩
theorem IsTernaryTree.two_le_ncard_leafSet [Fintype ι] {T : SimpleGraph ι}
    (hT : IsTernaryTree T) : 2 ≤ (leafSet T).ncard := by
  classical
  obtain ⟨u⟩ := hT.isTree.connected.nonempty
  have hex_adj : ∃ w, T.Adj u w := by
    by_cases hleaf : IsLeaf T u
    · obtain ⟨w, hw, _⟩ := hT.exists_adj_of_isLeaf hleaf
      exact ⟨w, hw⟩
    · obtain ⟨w₁, _, _, _, _, _, hiff⟩ := hT.exists_three_adj_of_not_isLeaf hleaf
      exact ⟨w₁, (hiff w₁).2 (Or.inl rfl)⟩
  obtain ⟨w, hadj⟩ := hex_adj
  obtain ⟨t₁, ht₁_leaf, ht₁_comp⟩ := exists_leaf_in_treeComponent hT hadj
  obtain ⟨t₂, ht₂_leaf, ht₂_comp⟩ := exists_leaf_in_treeComponent hT hadj.symm
  have hne : t₁ ≠ t₂ := fun h ↦
    (notMem_treeComponent_iff hT.isTree hadj).2 (h ▸ ht₂_comp) ht₁_comp
  have hsub : ({t₁, t₂} : Set ι) ⊆ leafSet T := by
    rintro x (rfl | rfl) <;> assumption
  have hcard : ({t₁, t₂} : Set ι).ncard = 2 := Set.ncard_pair hne
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega
theorem IsExactTreeLabelling.compl_eq_union_of_degree_three [Fintype ι] {E : Set β}
    {κ : Set β → ℤ} {𝒜 : Set (Set β)} {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (hα : IsExactTreeLabelling E κ 𝒜 T α) {u : ι} {f f₁ f₂ : Sym2 ι}
    (hf : IsTreeIncidence T u f) (hf₁ : IsTreeIncidence T u f₁) (hf₂ : IsTreeIncidence T u f₂)
    (hne1 : f ≠ f₁) (hne2 : f ≠ f₂) (hne12 : f₁ ≠ f₂) :
    α u f₁ ∪ α u f₂ = E \ α u f ∧ α u f₁ ∩ α u f₂ = ∅ := by
  have hunion := hα.isTreeLabelling.degree_three_union_eq hf hf₁ hf₂ hne1 hne2 hne12
  have hdisj1 : α u f ∩ α u f₁ = ∅ := hα.isExactFork ⟨hf, hf₁, hne1⟩
  have hdisj2 : α u f ∩ α u f₂ = ∅ := hα.isExactFork ⟨hf, hf₂, hne2⟩
  have hdisj12 : α u f₁ ∩ α u f₂ = ∅ := hα.isExactFork ⟨hf₁, hf₂, hne12⟩
  refine ⟨?_, hdisj12⟩
  ext x
  have hx1 : x ∈ α u f → x ∉ α u f₁ := fun h1 h2 ↦
    Set.notMem_empty x (hdisj1 ▸ ⟨h1, h2⟩)
  have hx2 : x ∈ α u f → x ∉ α u f₂ := fun h1 h2 ↦
    Set.notMem_empty x (hdisj2 ▸ ⟨h1, h2⟩)
  simp only [Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro (h | h)
    · exact ⟨hunion ▸ Or.inl (Or.inr h), fun hf_mem ↦ hx1 hf_mem h⟩
    · exact ⟨hunion ▸ Or.inr h, fun hf_mem ↦ hx2 hf_mem h⟩
  · rintro ⟨hxE, hnot⟩
    rw [← hunion] at hxE
    rcases hxE with (h | h) | h
    · exact (hnot h).elim
    · exact Or.inl h
    · exact Or.inr h
theorem theorem_3_3_proof [Fintype ι] {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (hα : IsExactTreeLabelling E κ 𝒜 T α) {u : ι} {f : Sym2 ι} (huf : IsTreeIncidence T u f) :
    (leafIncidencesIn T u f).PairwiseDisjoint (fun p ↦ E \ α p.1 p.2) ∧
    (⋃ p ∈ leafIncidencesIn T u f, (E \ α p.1 p.2)) = E \ α u f := by
  have hT := hα.isTreeLabelling.isTernaryTree
  suffices ∀ n : ℕ, ∀ u : ι, ∀ f : Sym2 ι, IsTreeIncidence T u f →
      (treeComponent T u f).ncard = n →
      (leafIncidencesIn T u f).PairwiseDisjoint (fun p ↦ E \ α p.1 p.2) ∧
      (⋃ p ∈ leafIncidencesIn T u f, (E \ α p.1 p.2)) = E \ α u f by
    exact this (treeComponent T u f).ncard u f huf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u f huf hcard
    obtain ⟨w, hadj, rfl⟩ := isTreeIncidence_iff_exists_adj.1 huf
    by_cases hleaf : IsLeaf T u
    · have hcomp := treeComponent_eq_singleton_of_isLeaf hT hadj hleaf
      have hset : leafIncidencesIn T u s(u, w) = {(u, s(u, w))} := by
        ext ⟨v, e⟩
        change (IsTreeIncidence T v e ∧ IsLeaf T v ∧ v ∈ treeComponent T u s(u, w)) ↔
          (v, e) = (u, s(u, w))
        rw [hcomp, Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨hve, _, rfl⟩
          refine ⟨rfl, ?_⟩
          obtain ⟨z, hadj_z, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hve
          obtain ⟨z₀, _, hz₀⟩ := hT.exists_adj_of_isLeaf hleaf
          have : z = w := (hz₀ z hadj_z).trans (hz₀ w hadj).symm
          rw [this]
        · rintro ⟨rfl, rfl⟩
          exact ⟨huf, hleaf, rfl⟩
      rw [hset]
      simp
    · obtain ⟨u₁, u₂, hw₁, hw₂, hu12, hiff⟩ := hT.exists_other_two_adj hleaf hadj
      have hadj₁ : T.Adj u u₁ := (hiff u₁).2 (Or.inr (Or.inl rfl))
      have hadj₂ : T.Adj u u₂ := (hiff u₂).2 (Or.inr (Or.inr rfl))
      obtain ⟨hcomp_eq, _hcomp_disj, hu_not₁, hu_not₂⟩ :=
        treeComponent_split_of_not_isLeaf hT hadj hw₁ hw₂ hu12 hiff
      let f₁ := s(u₁, u)
      let f₂ := s(u₂, u)
      have hf₁_inc : IsTreeIncidence T u₁ f₁ := isTreeIncidence_iff_adj.2 hadj₁.symm
      have hf₂_inc : IsTreeIncidence T u₂ f₂ := isTreeIncidence_iff_adj.2 hadj₂.symm
      have hlt₁ : (treeComponent T u₁ f₁).ncard < n := by
        rw [← hcard]
        refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)
        · rw [hcomp_eq]
          exact Set.subset_union_of_subset_left Set.subset_union_right _
        · intro hsub
          have hu_mem : u ∈ treeComponent T u s(u, w) := Reachable.rfl
          exact hu_not₁ (hsub hu_mem)
      have hlt₂ : (treeComponent T u₂ f₂).ncard < n := by
        rw [← hcard]
        refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)
        · rw [hcomp_eq]
          exact Set.subset_union_right
        · intro hsub
          have hu_mem : u ∈ treeComponent T u s(u, w) := Reachable.rfl
          exact hu_not₂ (hsub hu_mem)
      obtain ⟨hdisj₁, hunion₁⟩ := ih _ hlt₁ u₁ f₁ hf₁_inc rfl
      obtain ⟨hdisj₂, hunion₂⟩ := ih _ hlt₂ u₂ f₂ hf₂_inc rfl
      have hleaf_union :
          leafIncidencesIn T u s(u, w) =
            leafIncidencesIn T u₁ f₁ ∪ leafIncidencesIn T u₂ f₂ := by
        ext ⟨v, e⟩
        change (IsTreeIncidence T v e ∧ IsLeaf T v ∧ v ∈ treeComponent T u s(u, w)) ↔
          (IsTreeIncidence T v e ∧ IsLeaf T v ∧ v ∈ treeComponent T u₁ f₁) ∨
          (IsTreeIncidence T v e ∧ IsLeaf T v ∧ v ∈ treeComponent T u₂ f₂)
        rw [hcomp_eq]
        simp only [Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hve, hv_leaf, (rfl | hv₁) | hv₂⟩
          · exact (hleaf hv_leaf).elim
          · exact Or.inl ⟨hve, hv_leaf, hv₁⟩
          · exact Or.inr ⟨hve, hv_leaf, hv₂⟩
        · rintro (⟨hve, hv_leaf, hv₁⟩ | ⟨hve, hv_leaf, hv₂⟩)
          · exact ⟨hve, hv_leaf, Or.inl (Or.inr hv₁)⟩
          · exact ⟨hve, hv_leaf, Or.inr hv₂⟩
      have hf₁_u : IsTreeIncidence T u f₁ := isTreeIncidence_symm hadj₁.symm
      have hf₂_u : IsTreeIncidence T u f₂ := isTreeIncidence_symm hadj₂.symm
      have hne_f1 : s(u, w) ≠ f₁ := by
        rw [show f₁ = s(u, u₁) from Sym2.eq_swap]
        exact sym2_mk_eq_left_iff.not.2 hw₁
      have hne_f2 : s(u, w) ≠ f₂ := by
        rw [show f₂ = s(u, u₂) from Sym2.eq_swap]
        exact sym2_mk_eq_left_iff.not.2 hw₂
      have hne_12 : f₁ ≠ f₂ := by
        rw [show f₁ = s(u, u₁) from Sym2.eq_swap, show f₂ = s(u, u₂) from Sym2.eq_swap]
        exact sym2_mk_eq_left_iff.not.2 hu12
      obtain ⟨hu_union, hu_inter⟩ :=
        hα.compl_eq_union_of_degree_three huf hf₁_u hf₂_u hne_f1 hne_f2 hne_12
      have hcompl₁ : E \ α u₁ f₁ = α u f₁ := by
        rw [hα.isTreeLabelling.compl_eq hadj₁.symm,
          Set.sdiff_sdiff_cancel_left (hα.isTreeLabelling.subset_of_inc hf₁_u)]
      have hcompl₂ : E \ α u₂ f₂ = α u f₂ := by
        rw [hα.isTreeLabelling.compl_eq hadj₂.symm,
          Set.sdiff_sdiff_cancel_left (hα.isTreeLabelling.subset_of_inc hf₂_u)]
      rw [hleaf_union]
      refine ⟨?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ hp_ne
        have hcross : ∀ (q₁ q₂ : ι × Sym2 ι),
            q₁ ∈ leafIncidencesIn T u₁ f₁ → q₂ ∈ leafIncidencesIn T u₂ f₂ →
            Disjoint (E \ α q₁.1 q₁.2) (E \ α q₂.1 q₂.2) := by
          intro q₁ q₂ hq₁ hq₂
          have hsub₁ : E \ α q₁.1 q₁.2 ⊆ α u f₁ := by
            rw [← hcompl₁, ← hunion₁]
            exact Set.subset_biUnion_of_mem (u := fun p : ι × Sym2 ι ↦ E \ α p.1 p.2) hq₁
          have hsub₂ : E \ α q₂.1 q₂.2 ⊆ α u f₂ := by
            rw [← hcompl₂, ← hunion₂]
            exact Set.subset_biUnion_of_mem (u := fun p : ι × Sym2 ι ↦ E \ α p.1 p.2) hq₂
          exact Set.disjoint_iff_inter_eq_empty.2
            (Set.Subset.antisymm
              ((Set.inter_subset_inter hsub₁ hsub₂).trans hu_inter.subset)
              (Set.empty_subset _))
        rcases hp₁ with hp₁ | hp₁ <;> rcases hp₂ with hp₂ | hp₂
        · exact hdisj₁ hp₁ hp₂ hp_ne
        · exact hcross p₁ p₂ hp₁ hp₂
        · exact (hcross p₂ p₁ hp₂ hp₁).symm
        · exact hdisj₂ hp₁ hp₂ hp_ne
      · rw [Set.biUnion_union, hunion₁, hunion₂, hcompl₁, hcompl₂, hu_union]
end GraphMinor.GM10
end
section
namespace GraphMinor.GM10
open SimpleGraph
variable {β : Type} {ι ι' : Type}
theorem degree_eq_of_neighborEquiv [Fintype ι'] [Fintype ι]
    {T' : SimpleGraph ι'} {T : SimpleGraph ι} {u' : ι'} {u : ι}
    (e : {w' // T'.Adj u' w'} ≃ {w // T.Adj u w}) :
    by classical exact T'.degree u' = T.degree u := by
  classical
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr e
theorem isLeaf_iff_of_neighborEquiv [Fintype ι'] [Fintype ι]
    {T' : SimpleGraph ι'} {T : SimpleGraph ι} {u' : ι'} {u : ι}
    (e : {w' // T'.Adj u' w'} ≃ {w // T.Adj u w}) :
    IsLeaf T' u' ↔ IsLeaf T u := by
  classical
  simp only [IsLeaf, degree_eq_of_neighborEquiv e]
theorem degree_three_union_eq_of_neighborEquiv [Fintype ι'] [Fintype ι]
    {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    {T' : SimpleGraph ι'} {T : SimpleGraph ι}
    {α' : ι' → Sym2 ι' → Set β} {α : ι → Sym2 ι → Set β}
    (hα : IsTreeLabelling E κ 𝒜 T α) {u' : ι'} {u : ι}
    (e : {w' // T'.Adj u' w'} ≃ {w // T.Adj u w})
    (hsub : ∀ w' (hw' : T'.Adj u' w'), α u s(u, (e ⟨w', hw'⟩).1) ⊆ α' u' s(u', w'))
    (hsubE : ∀ w' (_hw' : T'.Adj u' w'), α' u' s(u', w') ⊆ E)
    {f₁' f₂' f₃' : Sym2 ι'}
    (hf₁' : IsTreeIncidence T' u' f₁') (hf₂' : IsTreeIncidence T' u' f₂')
    (hf₃' : IsTreeIncidence T' u' f₃')
    (h12' : f₁' ≠ f₂') (h13' : f₁' ≠ f₃') (h23' : f₂' ≠ f₃') :
    α' u' f₁' ∪ α' u' f₂' ∪ α' u' f₃' = E := by
  obtain ⟨w₁', hw₁', rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf₁'
  obtain ⟨w₂', hw₂', rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf₂'
  obtain ⟨w₃', hw₃', rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf₃'
  have hne12 : w₁' ≠ w₂' := fun h ↦ h12' (by rw [h])
  have hne13 : w₁' ≠ w₃' := fun h ↦ h13' (by rw [h])
  have hne23 : w₂' ≠ w₃' := fun h ↦ h23' (by rw [h])
  let w₁ := e ⟨w₁', hw₁'⟩
  let w₂ := e ⟨w₂', hw₂'⟩
  let w₃ := e ⟨w₃', hw₃'⟩
  have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hne12 (Subtype.ext_iff.1 (e.injective (Subtype.ext h)))
  have hw13 : w₁.1 ≠ w₃.1 := fun h ↦ hne13 (Subtype.ext_iff.1 (e.injective (Subtype.ext h)))
  have hw23 : w₂.1 ≠ w₃.1 := fun h ↦ hne23 (Subtype.ext_iff.1 (e.injective (Subtype.ext h)))
  have hf₁ : IsTreeIncidence T u s(u, w₁.1) := isTreeIncidence_iff_adj.2 w₁.2
  have hf₂ : IsTreeIncidence T u s(u, w₂.1) := isTreeIncidence_iff_adj.2 w₂.2
  have hf₃ : IsTreeIncidence T u s(u, w₃.1) := isTreeIncidence_iff_adj.2 w₃.2
  have he12 : s(u, w₁.1) ≠ s(u, w₂.1) := sym2_mk_eq_left_iff.not.2 hw12
  have he13 : s(u, w₁.1) ≠ s(u, w₃.1) := sym2_mk_eq_left_iff.not.2 hw13
  have he23 : s(u, w₂.1) ≠ s(u, w₃.1) := sym2_mk_eq_left_iff.not.2 hw23
  have hunion := hα.degree_three_union_eq hf₁ hf₂ hf₃ he12 he13 he23
  refine Set.Subset.antisymm
    (Set.union_subset (Set.union_subset (hsubE w₁' hw₁') (hsubE w₂' hw₂')) (hsubE w₃' hw₃')) ?_
  intro x hx
  rw [← hunion] at hx
  rcases hx with (hx | hx) | hx
  · exact Or.inl (Or.inl (hsub w₁' hw₁' hx))
  · exact Or.inl (Or.inr (hsub w₂' hw₂' hx))
  · exact Or.inr (hsub w₃' hw₃' hx)
theorem isExactFork_of_neighborEquiv
    {T' : SimpleGraph ι'} {T : SimpleGraph ι}
    {α' : ι' → Sym2 ι' → Set β} {α : ι → Sym2 ι → Set β}
    {u' : ι'} {u : ι}
    (e : {w' // T'.Adj u' w'} ≃ {w // T.Adj u w})
    (heq : ∀ w' (hw' : T'.Adj u' w'), α' u' s(u', w') = α u s(u, (e ⟨w', hw'⟩).1))
    (hex : ∀ ⦃f₁ f₂ : Sym2 ι⦄, IsFork T u f₁ f₂ → IsExactFork α u f₁ f₂)
    {f₁' f₂' : Sym2 ι'} (hf' : IsFork T' u' f₁' f₂') :
    IsExactFork α' u' f₁' f₂' := by
  obtain ⟨w₁', hw₁', rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf'.1
  obtain ⟨w₂', hw₂', rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf'.2.1
  have hne : w₁' ≠ w₂' := fun h ↦ hf'.2.2 (by rw [h])
  let w₁ := e ⟨w₁', hw₁'⟩
  let w₂ := e ⟨w₂', hw₂'⟩
  have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext_iff.1 (e.injective (Subtype.ext h)))
  have hf : IsFork T u s(u, w₁.1) s(u, w₂.1) :=
    ⟨isTreeIncidence_iff_adj.2 w₁.2, isTreeIncidence_iff_adj.2 w₂.2,
     sym2_mk_eq_left_iff.not.2 hw12⟩
  dsimp [IsExactFork]
  rw [heq w₁' hw₁', heq w₂' hw₂']
  exact hex hf
private theorem degree_eq_degree {V : Type} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ :=
  Subsingleton.elim inst₁ inst₂ ▸ rfl
theorem exists_isTreeLabelling_of_empty {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    (hE : E = ∅) (heff : IsEfficient E κ ∅) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
      IsTreeLabelling E κ 𝒜 T α := by
  let T : SimpleGraph (Fin 2) := ⊤
  let α : Fin 2 → Sym2 (Fin 2) → Set β := fun _ _ ↦ ∅
  have hcard : Nat.card T.edgeSet + 1 = Nat.card (Fin 2) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← T.edgeFinset_card]
    decide
  have hT_tree : T.IsTree := isTree_iff_connected_and_card.2 ⟨connected_top, hcard⟩
  have hT : IsTernaryTree T := by
    refine ⟨hT_tree, fun v ↦ Or.inl ?_⟩
    rw [degree_eq_degree T v _ inferInstance]
    fin_cases v <;> decide
  refine ⟨Fin 2, inferInstance, T, α, hT, ?_, ?_, ?_, ?_⟩
  · intro _ _ _
    exact heff
  · intro u v _
    simp [α, hE]
  · intro v e _ _
    left
    simp [α, hE]
  · intro v e₁ e₂ e₃ _ _ _ _ _ _
    simp [α, hE]
def starFourGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨by rintro _ _ (h | h); exact Or.inr h; exact Or.inl h⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩
instance : DecidableRel starFourGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))
theorem isTernaryTree_starFourGraph : IsTernaryTree starFourGraph := by
  have hconn : starFourGraph.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 4, starFourGraph.Reachable 0 x := by
      intro x
      by_cases hx : x = 0
      · subst hx; exact Reachable.rfl
      · exact Adj.reachable (Or.inl ⟨rfl, hx⟩)
    exact (h0 u).symm.trans (h0 v)
  have hcard : Nat.card starFourGraph.edgeSet + 1 = Nat.card (Fin 4) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← starFourGraph.edgeFinset_card]
    decide
  refine ⟨isTree_iff_connected_and_card.2 ⟨hconn, hcard⟩, fun v ↦ ?_⟩
  rw [degree_eq_degree starFourGraph v _ inferInstance]
  fin_cases v <;> decide
theorem exists_isTreeLabelling_of_three_sets {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    (hκ : IsConnectivityFunction E κ) (h𝒜 : ∀ A ∈ 𝒜, IsEfficient E κ A)
    {X₁ X₂ X₃ : Set β}
    (heff₁ : IsEfficient E κ X₁) (heff₂ : IsEfficient E κ X₂) (heff₃ : IsEfficient E κ X₃)
    (hsub₁ : ∃ A ∈ 𝒜, X₁ ⊆ A) (hsub₂ : ∃ A ∈ 𝒜, X₂ ⊆ A) (hsub₃ : ∃ A ∈ 𝒜, X₃ ⊆ A)
    (hunion : X₁ ∪ X₂ ∪ X₃ = E) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
      IsTreeLabelling E κ 𝒜 T α := by
  let X : Fin 4 → Set β := fun i ↦
    if i = 1 then X₁ else if i = 2 then X₂ else if i = 3 then X₃ else ∅
  have hX_eff : ∀ i : Fin 4, i ≠ 0 → IsEfficient E κ (X i) := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact heff₁
    · exact heff₂
    · exact heff₃
  have hX_sub : ∀ i : Fin 4, i ≠ 0 → ∃ A ∈ 𝒜, X i ⊆ A := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact hsub₁
    · exact hsub₂
    · exact hsub₃
  let α : Fin 4 → Sym2 (Fin 4) → Set β := fun v e ↦
    if v = 0 then
      if e = s(0, 1) then X₁ else if e = s(0, 2) then X₂ else X₃
    else
      E \ X v
  have hα0 : ∀ i : Fin 4, i ≠ 0 → α 0 s(0, i) = X i := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · simp [α, X]
    · simp [α, X]
    · simp [α, X]
  refine ⟨Fin 4, inferInstance, starFourGraph, α, isTernaryTree_starFourGraph, ?_, ?_, ?_, ?_⟩
  · intro v e hinc
    obtain ⟨w, hadj, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hinc
    rcases hadj with ⟨rfl, hw⟩ | ⟨rfl, hv⟩
    · rw [hα0 w hw]
      exact hX_eff w hw
    · have : α v s(v, 0) = E \ X v := by simp [α, hv]
      rw [this]
      exact (hX_eff v hv).compl hκ
  · intro u v hadj
    rcases hadj with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · have h1 : α 0 s(0, v) = X v := hα0 v hv
      have h2 : α v s(0, v) = E \ X v := by simp [α, hv]
      rw [h1, h2, Set.sdiff_sdiff_cancel_left (hX_eff v hv).1]
    · have h1 : α u s(u, 0) = E \ X u := by simp [α, hu]
      have h2 : α 0 s(u, 0) = X u := by
        rw [Sym2.eq_swap]
        exact hα0 u hu
      rw [h1, h2]
  · intro v e hinc hleaf
    have hv0 : v ≠ 0 := by
      rintro rfl
      have hdeg3 : starFourGraph.degree (0 : Fin 4) = 3 := by decide
      dsimp [IsLeaf] at hleaf
      rw [degree_eq_degree starFourGraph 0 _ inferInstance] at hleaf
      omega
    have hαv : α v e = E \ X v := by simp [α, hv0]
    obtain ⟨A, hA_mem, hXA⟩ := hX_sub v hv0
    right
    refine ⟨A, hA_mem, ?_⟩
    rw [hαv]
    refine Set.Subset.antisymm (Set.union_subset Set.sdiff_subset (h𝒜 A hA_mem).1) ?_
    intro y hy
    by_cases hyX : y ∈ X v
    · exact Or.inr (hXA hyX)
    · exact Or.inl ⟨hy, hyX⟩
  · intro v e₁ e₂ e₃ h₁ h₂ h₃ h12 h13 h23
    have hv0 : v = 0 := by
      by_contra hv0
      obtain ⟨w₁, hw₁, rfl⟩ := isTreeIncidence_iff_exists_adj.1 h₁
      obtain ⟨w₂, hw₂, rfl⟩ := isTreeIncidence_iff_exists_adj.1 h₂
      have hw₁0 : w₁ = 0 := by
        rcases hw₁ with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hv0 h).elim
        · exact h
      have hw₂0 : w₂ = 0 := by
        rcases hw₂ with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hv0 h).elim
        · exact h
      exact h12 (by rw [hw₁0, hw₂0])
    subst hv0
    obtain ⟨w₁, hw₁, rfl⟩ := isTreeIncidence_iff_exists_adj.1 h₁
    obtain ⟨w₂, hw₂, rfl⟩ := isTreeIncidence_iff_exists_adj.1 h₂
    obtain ⟨w₃, hw₃, rfl⟩ := isTreeIncidence_iff_exists_adj.1 h₃
    have hw₁_ne : w₁ ≠ 0 := by
      rcases hw₁ with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (h rfl).elim
    have hw₂_ne : w₂ ≠ 0 := by
      rcases hw₂ with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (h rfl).elim
    have hw₃_ne : w₃ ≠ 0 := by
      rcases hw₃ with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (h rfl).elim
    have hne12 : w₁ ≠ w₂ := fun h ↦ h12 (by rw [h])
    have hne13 : w₁ ≠ w₃ := fun h ↦ h13 (by rw [h])
    have hne23 : w₂ ≠ w₃ := fun h ↦ h23 (by rw [h])
    rw [hα0 w₁ hw₁_ne, hα0 w₂ hw₂_ne, hα0 w₃ hw₃_ne]
    have hmem_123 : ∀ w : Fin 4, w ≠ 0 → w ∈ ({1, 2, 3} : Finset (Fin 4)) := by
      intro w hw
      fin_cases w
      · exact (hw rfl).elim
      · decide
      · decide
      · decide
    have hset : ({w₁, w₂, w₃} : Finset (Fin 4)) = {1, 2, 3} := by
      have hsub : ({w₁, w₂, w₃} : Finset (Fin 4)) ⊆ {1, 2, 3} := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h
        · rw [h]; exact hmem_123 w₁ hw₁_ne
        · rw [h]; exact hmem_123 w₂ hw₂_ne
        · rw [h]; exact hmem_123 w₃ hw₃_ne
      have hcard : ({w₁, w₂, w₃} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [hne12, hne13, hne23]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    have h1_mem : (1 : Fin 4) ∈ ({w₁, w₂, w₃} : Finset (Fin 4)) := by rw [hset]; decide
    have h2_mem : (2 : Fin 4) ∈ ({w₁, w₂, w₃} : Finset (Fin 4)) := by rw [hset]; decide
    have h3_mem : (3 : Fin 4) ∈ ({w₁, w₂, w₃} : Finset (Fin 4)) := by rw [hset]; decide
    refine Set.Subset.antisymm
      (Set.union_subset (Set.union_subset (hX_eff w₁ hw₁_ne).1 (hX_eff w₂ hw₂_ne).1)
        (hX_eff w₃ hw₃_ne).1) ?_
    rw [← hunion]
    have hsub_i : ∀ i : Fin 4, i ∈ ({w₁, w₂, w₃} : Finset (Fin 4)) →
        X i ⊆ X w₁ ∪ X w₂ ∪ X w₃ := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact Set.subset_union_of_subset_left Set.subset_union_left _
      · exact Set.subset_union_of_subset_left Set.subset_union_right _
      · exact Set.subset_union_right
    exact Set.union_subset (Set.union_subset (hsub_i 1 h1_mem) (hsub_i 2 h2_mem))
      (hsub_i 3 h3_mem)
theorem exists_smaller_exactTreeLabelling_of_leaf_eq [Fintype ι]
    {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (hα : IsExactTreeLabelling E κ 𝒜 T α)
    {v₀ v : ι} (hleaf₀ : IsLeaf T v₀) (hadj₀ : T.Adj v₀ v)
    (hα_v₀ : α v₀ s(v₀, v) = E) (hv_not_leaf : ¬ IsLeaf T v) :
    ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (α' : ι' → Sym2 ι' → Set β),
      Fintype.card ι' < Fintype.card ι ∧ IsExactTreeLabelling E κ 𝒜 T' α' := by
  classical
  have hT := hα.isTreeLabelling.isTernaryTree
  have hne_v₀v : v₀ ≠ v := hadj₀.ne
  obtain ⟨_, _, hv₀_uniq⟩ := hT.exists_adj_of_isLeaf hleaf₀
  have hv₀_adj_iff : ∀ x, T.Adj v₀ x ↔ x = v :=
    fun x ↦ ⟨fun hx ↦ (hv₀_uniq x hx).trans (hv₀_uniq v hadj₀).symm, fun hx ↦ hx.symm ▸ hadj₀⟩
  obtain ⟨v₁, v₂, hv₀1, hv₀2, hv12, hv_adj_iff⟩ :=
    hT.exists_other_two_adj hv_not_leaf hadj₀.symm
  have hadj₁ : T.Adj v v₁ := (hv_adj_iff v₁).2 (Or.inr (Or.inl rfl))
  have hadj₂ : T.Adj v v₂ := (hv_adj_iff v₂).2 (Or.inr (Or.inr rfl))
  have hv1_ne_v : v₁ ≠ v := hadj₁.ne.symm
  have hv2_ne_v : v₂ ≠ v := hadj₂.ne.symm
  have hnot_adj12 : ¬ T.Adj v₁ v₂ := by
    intro hadj12
    let p₁ : T.Walk v₁ v₂ := Walk.cons hadj12 Walk.nil
    let p₂ : T.Walk v₁ v₂ := Walk.cons hadj₁.symm (Walk.cons hadj₂ Walk.nil)
    have hp₁ : p₁.IsPath := Walk.IsPath.nil.cons (by simp [hv12])
    have hp₂ : p₂.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨Walk.IsPath.nil.cons (by simp [hadj₂.ne]), ?_⟩
      simp [hv1_ne_v, hv12]
    have heq : p₁ = p₂ :=
      congrArg Subtype.val ((hT.isTree.isAcyclic.subsingleton_path v₁ v₂).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
    have hlen := congrArg Walk.length heq
    simp [p₁, p₂] at hlen
  let S : Set ι := {u : ι | u ≠ v₀ ∧ u ≠ v}
  let v₁' : S := ⟨v₁, hv₀1.symm, hv1_ne_v⟩
  let v₂' : S := ⟨v₂, hv₀2.symm, hv2_ne_v⟩
  have hv12' : v₁' ≠ v₂' := fun h ↦ hv12 (Subtype.ext_iff.1 h)
  let G₀ : SimpleGraph S := T.induce S
  let T' : SimpleGraph S := G₀ ⊔ SimpleGraph.edge v₁' v₂'
  have hadj_T'_iff : ∀ u' w' : S,
      T'.Adj u' w' ↔ T.Adj u'.1 w'.1 ∨ (u' = v₁' ∧ w' = v₂') ∨ (u' = v₂' ∧ w' = v₁') := by
    intro u' w'
    simp only [T', G₀, sup_adj, SimpleGraph.edge_adj]
    change T.Adj u'.1 w'.1 ∨ _ ↔ _
    constructor
    · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hv12'⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hv12'.symm⟩
  have hnot_reach_G₀ : ¬ G₀.Reachable v₁' v₂' := by
    rintro ⟨w⟩
    let q := w.toPath
    let embS : G₀ ↪g T := SimpleGraph.Embedding.induce S
    let qT := q.1.map embS.toHom
    have hqT_path : qT.IsPath := q.2.map embS.injective
    let p₂ : T.Walk v₁ v₂ := Walk.cons hadj₁.symm (Walk.cons hadj₂ Walk.nil)
    have hp₂ : p₂.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨Walk.IsPath.nil.cons (by simp [hadj₂.ne]), ?_⟩
      simp [hv1_ne_v, hv12]
    have heq : qT = p₂ :=
      congrArg Subtype.val
        ((hT.isTree.isAcyclic.subsingleton_path v₁ v₂).elim ⟨qT, hqT_path⟩ ⟨p₂, hp₂⟩)
    have hv_mem : v ∈ (q.1.map embS.toHom).support := by
      change v ∈ qT.support
      rw [heq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [Walk.support_map] at hv_mem
    obtain ⟨u', _, hu'_eq⟩ := List.mem_map.1 hv_mem
    exact u'.2.2 hu'_eq
  have hT'_acyc : T'.IsAcyclic :=
    (hT.isTree.isAcyclic.induce S).sup_edge_of_not_reachable hnot_reach_G₀
  have hT'_conn : T'.Connected := by
    have : Nonempty S := ⟨v₁'⟩
    refine Connected.mk fun u' w' ↦ ?_
    suffices ∀ x' : S, T'.Reachable x' v₁' from (this u').trans (this w').symm
    intro x'
    obtain ⟨p, hp⟩ := hT.isTree.connected.exists_isPath x'.1 v
    have hnot_nil : ¬ p.Nil := Walk.not_nil_of_ne x'.2.2
    let z := p.penultimate
    have hadj_z : T.Adj z v := p.adj_penultimate hnot_nil
    let q : T.Walk x'.1 z := p.dropLast
    have hp_supp : q.support ++ [v] = p.support := p.support_dropLast_concat hnot_nil
    have hnodup : (q.support ++ [v]).Nodup := hp_supp.symm ▸ hp.support_nodup
    have hv_not_q : v ∉ q.support := fun hv_q ↦
      List.disjoint_of_nodup_append hnodup hv_q (List.mem_singleton_self v)
    have hv₀_not_q : v₀ ∉ q.support := by
      intro hv₀_q
      let q₁ := q.takeUntil v₀ hv₀_q
      have hq₁_not_nil : ¬ q₁.Nil := Walk.not_nil_of_ne x'.2.1
      have hadj_pen : T.Adj q₁.penultimate v₀ := q₁.adj_penultimate hq₁_not_nil
      have hpen_eq_v : q₁.penultimate = v := (hv₀_adj_iff _).1 hadj_pen.symm
      have hv_in_q₁ : v ∈ q₁.support := hpen_eq_v ▸ q₁.getVert_mem_support (q₁.length - 1)
      exact hv_not_q (q.support_takeUntil_subset_support hv₀_q hv_in_q₁)
    have hq_in_S : ∀ y ∈ q.support, y ∈ S := by
      intro y hy
      refine ⟨?_, ?_⟩
      · rintro rfl; exact hv₀_not_q hy
      · rintro rfl; exact hv_not_q hy
    rcases (hv_adj_iff z).1 hadj_z.symm with hzv₀ | hzv₁ | hzv₂
    · exact (hv₀_not_q (hzv₀ ▸ q.end_mem_support)).elim
    · have hreach_G₀ : G₀.Reachable x' v₁' :=
        ⟨(q.induce S hq_in_S).copy (Subtype.ext rfl) (Subtype.ext hzv₁)⟩
      exact hreach_G₀.mono le_sup_left
    · have hreach_G₀ : G₀.Reachable x' v₂' :=
        ⟨(q.induce S hq_in_S).copy (Subtype.ext rfl) (Subtype.ext hzv₂)⟩
      have hadj12' : T'.Adj v₂' v₁' := (hadj_T'_iff v₂' v₁').2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact (hreach_G₀.mono le_sup_left).trans hadj12'.reachable
  have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  let origNeighbor (u' w' : S) : ι :=
    if (u' = v₁' ∧ w' = v₂') ∨ (u' = v₂' ∧ w' = v₁') then v else w'.1
  let invNeighbor (u' : S) (w : ι) : S :=
    if hw : w ≠ v₀ ∧ w ≠ v then ⟨w, hw⟩ else if u' = v₁' then v₂' else v₁'
  have horig_adj : ∀ (u' w' : S), T'.Adj u' w' → T.Adj u'.1 (origNeighbor u' w') := by
    intro u' w' hw'
    dsimp [origNeighbor]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj₁.symm
      · exact hadj₂.symm
    · rcases (hadj_T'_iff u' w').1 hw' with hadj | h1 | h2
      · exact hadj
      · exact (h (Or.inl h1)).elim
      · exact (h (Or.inr h2)).elim
  have hinv_adj : ∀ (u' : S) (w : ι), T.Adj u'.1 w → T'.Adj u' (invNeighbor u' w) := by
    intro u' w hw
    dsimp [invNeighbor]
    split_ifs with hwS hu1
    · exact (hadj_T'_iff _ _).2 (Or.inl hw)
    · exact (hadj_T'_iff _ _).2 (Or.inr (Or.inl ⟨hu1, rfl⟩))
    · have hwv : w = v := by
        by_contra hne_v
        apply hwS
        refine ⟨?_, hne_v⟩
        rintro rfl
        exact u'.2.2 ((hv₀_adj_iff u'.1).1 hw.symm)
      subst hwv
      refine (hadj_T'_iff _ _).2 (Or.inr (Or.inr ⟨?_, rfl⟩))
      rcases (hv_adj_iff u'.1).1 hw.symm with h0 | h1 | h2
      · exact (u'.2.1 h0).elim
      · exact (hu1 (Subtype.ext h1)).elim
      · exact Subtype.ext h2
  let hneigh_equiv : ∀ u' : S, {w' : S // T'.Adj u' w'} ≃ {w : ι // T.Adj u'.1 w} := fun u' ↦
    { toFun := fun ⟨w', hw'⟩ ↦ ⟨origNeighbor u' w', horig_adj u' w' hw'⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨invNeighbor u' w, hinv_adj u' w hw⟩
      left_inv := by
        rintro ⟨w', hw'⟩
        ext
        dsimp [origNeighbor, invNeighbor]
        by_cases hpair : (u' = v₁' ∧ w' = v₂') ∨ (u' = v₂' ∧ w' = v₁')
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp
          · simp [hv12'.symm]
        · simp [hpair, w'.2.1, w'.2.2]
      right_inv := by
        rintro ⟨w, hw⟩
        ext
        dsimp [origNeighbor, invNeighbor]
        by_cases hwS : w ≠ v₀ ∧ w ≠ v
        · have hnot_pair : ¬ ((u' = v₁' ∧ (⟨w, hwS⟩ : S) = v₂') ∨
              (u' = v₂' ∧ (⟨w, hwS⟩ : S) = v₁')) := by
            rintro (⟨rfl, heq⟩ | ⟨rfl, heq⟩)
            · have : w = v₂ := congrArg Subtype.val heq
              subst this
              exact hnot_adj12 hw
            · have : w = v₁ := congrArg Subtype.val heq
              subst this
              exact hnot_adj12 hw.symm
          simp [hwS, hnot_pair]
        · have hwv : w = v := by
            by_contra hne_v
            apply hwS
            refine ⟨?_, hne_v⟩
            rintro rfl
            exact u'.2.2 ((hv₀_adj_iff u'.1).1 hw.symm)
          subst hwv
          by_cases hu1 : u' = v₁'
          · subst hu1; simp
          · have hu2 : u' = v₂' := by
              rcases (hv_adj_iff u'.1).1 hw.symm with h0 | h1 | h2
              · exact (u'.2.1 h0).elim
              · exact (hu1 (Subtype.ext h1)).elim
              · exact Subtype.ext h2
            subst hu2
            simp [hv12'.symm] }
  let α' (u' : S) (f' : Sym2 S) : Set β :=
    if f' = s(v₁', v₂') then
      if u' = v₁' then α v₁ s(v₁, v) else α v₂ s(v₂, v)
    else
      α u'.1 (Sym2.map Subtype.val f')
  have hα'_eq : ∀ (u' w' : S) (hw' : T'.Adj u' w'),
      α' u' s(u', w') = α u'.1 s(u'.1, (hneigh_equiv u' ⟨w', hw'⟩).1) := by
    intro u' w' hw'
    change α' u' s(u', w') = α u'.1 s(u'.1, origNeighbor u' w')
    by_cases hpair : (u' = v₁' ∧ w' = v₂') ∨ (u' = v₂' ∧ w' = v₁')
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [α', origNeighbor, v₁', v₂']
      · have hswap : s(v₂', v₁') = s(v₁', v₂') := Sym2.eq_swap
        simp [α', origNeighbor, hswap, hv12'.symm, v₁', v₂']
    · have hne_edge : s(u', w') ≠ s(v₁', v₂') := by
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hpair (Or.inl ⟨h1, h2⟩)
        · exact hpair (Or.inr ⟨h1, h2⟩)
      simp [α', origNeighbor, hpair, hne_edge]
  have hT'_ternary : IsTernaryTree T' := by
    refine ⟨hT'_tree, fun u' ↦ ?_⟩
    rw [degree_eq_of_neighborEquiv (hneigh_equiv u')]
    exact hT.degree_eq_one_or_three u'.1
  have hα_v1_v2_compl : α v₁ s(v₁, v) = E \ α v₂ s(v₂, v) := by
    have hα_v_e₀ : α v s(v, v₀) = ∅ := by
      rw [hα.isTreeLabelling.compl_eq hadj₀.symm, Sym2.eq_swap, hα_v₀, Set.sdiff_self]
    have hinc0 : IsTreeIncidence T v s(v, v₀) := isTreeIncidence_iff_adj.2 hadj₀.symm
    have hinc1 : IsTreeIncidence T v s(v, v₁) := isTreeIncidence_iff_adj.2 hadj₁
    have hinc2 : IsTreeIncidence T v s(v, v₂) := isTreeIncidence_iff_adj.2 hadj₂
    have he01 : s(v, v₀) ≠ s(v, v₁) := sym2_mk_eq_left_iff.not.2 hv₀1
    have he02 : s(v, v₀) ≠ s(v, v₂) := sym2_mk_eq_left_iff.not.2 hv₀2
    have he12 : s(v, v₁) ≠ s(v, v₂) := sym2_mk_eq_left_iff.not.2 hv12
    obtain ⟨hunion_v, hinter_v⟩ :=
      hα.compl_eq_union_of_degree_three hinc0 hinc1 hinc2 he01 he02 he12
    rw [hα_v_e₀, Set.sdiff_empty] at hunion_v
    have h_v2_eq : α v s(v, v₂) = E \ α v s(v, v₁) := by
      ext x
      have hx_disj : x ∈ α v s(v, v₁) → x ∉ α v s(v, v₂) := fun h1 h2 ↦
        Set.notMem_empty x (hinter_v ▸ ⟨h1, h2⟩)
      simp only [Set.mem_sdiff]
      constructor
      · intro hx2
        exact ⟨hunion_v ▸ Or.inr hx2, fun hx1 ↦ hx_disj hx1 hx2⟩
      · rintro ⟨hxE, hx1⟩
        rw [← hunion_v] at hxE
        exact hxE.resolve_left hx1
    have h1 : α v₁ s(v₁, v) = E \ α v s(v, v₁) := by
      rw [hα.isTreeLabelling.compl_eq hadj₁.symm, Sym2.eq_swap]
    have h2 : E \ α v₂ s(v₂, v) = α v s(v, v₂) := by
      rw [hα.isTreeLabelling.compl_eq hadj₂.symm, Sym2.eq_swap,
        Set.sdiff_sdiff_cancel_left (hα.isTreeLabelling.subset_of_inc hinc2)]
    rw [h1, h2, h_v2_eq]
  have htree_lab' : IsTreeLabelling E κ 𝒜 T' α' := by
    refine ⟨hT'_ternary, ?_, ?_, ?_, ?_⟩
    · intro u' f' hf'
      obtain ⟨w', hw', rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf'
      rw [hα'_eq u' w' hw']
      exact hα.isTreeLabelling.isEfficient
        (isTreeIncidence_iff_adj.2 (hneigh_equiv u' ⟨w', hw'⟩).2)
    · intro u' w' hw'
      by_cases hpair : (u' = v₁' ∧ w' = v₂') ∨ (u' = v₂' ∧ w' = v₁')
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [α', ↓reduceIte, hv12'.symm]
          exact hα_v1_v2_compl
        · have hswap : s(v₂', v₁') = s(v₁', v₂') := Sym2.eq_swap
          simp only [α', hswap, ↓reduceIte, hv12'.symm]
          rw [hα_v1_v2_compl, Set.sdiff_sdiff_cancel_left
            (hα.isTreeLabelling.subset_of_inc (isTreeIncidence_iff_adj.2 hadj₂.symm))]
      · have hne_edge : s(u', w') ≠ s(v₁', v₂') := by
          intro heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hpair (Or.inl ⟨h1, h2⟩)
          · exact hpair (Or.inr ⟨h1, h2⟩)
        have hadj_u_w : T.Adj u'.1 w'.1 :=
          ((hadj_T'_iff u' w').1 hw').resolve_right hpair
        simp only [α', hne_edge, ↓reduceIte]
        exact hα.isTreeLabelling.compl_eq hadj_u_w
    · intro u' f' hf' hleaf'
      obtain ⟨w', hw', rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf'
      rw [hα'_eq u' w' hw']
      have hleaf_u : IsLeaf T u'.1 := (isLeaf_iff_of_neighborEquiv (hneigh_equiv u')).1 hleaf'
      exact hα.isTreeLabelling.leaf_eq_or_union_eq
        (isTreeIncidence_iff_adj.2 (hneigh_equiv u' ⟨w', hw'⟩).2) hleaf_u
    · intro u' f₁' f₂' f₃' hf₁' hf₂' hf₃' h12' h13' h23'
      exact degree_three_union_eq_of_neighborEquiv hα.isTreeLabelling (hneigh_equiv u')
        (fun w' hw' ↦ (hα'_eq u' w' hw').symm.subset)
        (fun w' hw' ↦ by
          rw [hα'_eq u' w' hw']
          exact hα.isTreeLabelling.subset_of_inc
            (isTreeIncidence_iff_adj.2 (hneigh_equiv u' ⟨w', hw'⟩).2))
        hf₁' hf₂' hf₃' h12' h13' h23'
  have hexact' : IsExactTreeLabelling E κ 𝒜 T' α' := by
    refine ⟨htree_lab', fun u' f₁' f₂' hf' ↦ ?_⟩
    exact isExactFork_of_neighborEquiv (hneigh_equiv u') (hα'_eq u')
      (fun _ _ hf ↦ hα.isExactFork hf) hf'
  have hcard_lt : Fintype.card S < Fintype.card ι :=
    Fintype.card_subtype_lt (x := v₀) (fun h ↦ h.1 rfl)
  let eFin := Fintype.equivFin S
  refine ⟨Fin (Fintype.card S), inferInstance, T'.map eFin.toEmbedding,
    fun v e ↦ α' (eFin.symm v) (e.map eFin.symm), ?_, hexact'.relabel eFin⟩
  simpa using hcard_lt
private abbrev SplicedVert {ι₂ ι₁ : Type} (t₁ : ι₂) (t₀ : ι₁) : Type _ :=
  {v : ι₂ // v ≠ t₁} ⊕ {u : ι₁ // u ≠ t₀}
private def splicedBaseGraph {ι₂ ι₁ : Type} (T₂ : SimpleGraph ι₂) (T₁ : SimpleGraph ι₁)
    (t₁ : ι₂) (t₀ : ι₁) : SimpleGraph (SplicedVert t₁ t₀) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inl v => T₂.Adj u.1 v.1
    | Sum.inr u, Sum.inr v => T₁.Adj u.1 v.1
    | _, _ => False
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact T₂.loopless.irrefl u.1 h
    · exact T₁.loopless.irrefl u.1 h⟩
private def splicedTree {ι₂ ι₁ : Type} (T₂ : SimpleGraph ι₂) (T₁ : SimpleGraph ι₁)
    {t₁ w₁ : ι₂} {t₀ s : ι₁} (hw₁ : w₁ ≠ t₁) (hs : s ≠ t₀) :
    SimpleGraph (SplicedVert t₁ t₀) :=
  splicedBaseGraph T₂ T₁ t₁ t₀ ⊔
    SimpleGraph.edge (Sum.inl ⟨w₁, hw₁⟩) (Sum.inr ⟨s, hs⟩)
private theorem splicedTree_adj_iff {ι₂ ι₁ : Type} {T₂ : SimpleGraph ι₂} {T₁ : SimpleGraph ι₁}
    {t₁ w₁ : ι₂} {t₀ s : ι₁} (hw₁ : w₁ ≠ t₁) (hs : s ≠ t₀)
    (x y : SplicedVert t₁ t₀) :
    (splicedTree T₂ T₁ hw₁ hs).Adj x y ↔
      (splicedBaseGraph T₂ T₁ t₁ t₀).Adj x y ∨
        (x = Sum.inl ⟨w₁, hw₁⟩ ∧ y = Sum.inr ⟨s, hs⟩) ∨
        (x = Sum.inr ⟨s, hs⟩ ∧ y = Sum.inl ⟨w₁, hw₁⟩) := by
  simp only [splicedTree, sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Sum.inl_ne_inr⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Sum.inr_ne_inl⟩
private theorem splicedTree_connected {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁]
    {T₂ : SimpleGraph ι₂} {T₁ : SimpleGraph ι₁}
    (hT₂ : IsTernaryTree T₂) (hT₁ : IsTernaryTree T₁)
    {t₁ w₁ : ι₂} {t₀ s : ι₁}
    (ht₁_leaf : IsLeaf T₂ t₁) (ht₀_leaf : IsLeaf T₁ t₀)
    (hw₁ : w₁ ≠ t₁) (hs : s ≠ t₀) :
    (splicedTree T₂ T₁ hw₁ hs).Connected := by
  classical
  let w₁' : {v : ι₂ // v ≠ t₁} := ⟨w₁, hw₁⟩
  let s' : {u : ι₁ // u ≠ t₀} := ⟨s, hs⟩
  have hT₂'_conn : (T₂.induce {t₁}ᶜ).Connected :=
    hT₂.isTree.connected.induce_compl_singleton_of_degree_eq_one
      (hT₂.degree_eq_one_of_isLeaf ht₁_leaf)
  have hT₁'_conn : (T₁.induce {t₀}ᶜ).Connected :=
    hT₁.isTree.connected.induce_compl_singleton_of_degree_eq_one
      (hT₁.degree_eq_one_of_isLeaf ht₀_leaf)
  let emb₂ : T₂.induce {t₁}ᶜ ↪g splicedBaseGraph T₂ T₁ t₁ t₀ :=
    { toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }
  let emb₁ : T₁.induce {t₀}ᶜ ↪g splicedBaseGraph T₂ T₁ t₁ t₀ :=
    { toFun := Sum.inr, inj' := Sum.inr_injective, map_rel_iff' := Iff.rfl }
  have : Nonempty (SplicedVert t₁ t₀) := ⟨Sum.inl w₁'⟩
  refine Connected.mk fun x y ↦ ?_
  have hreach_w₁' : ∀ z : SplicedVert t₁ t₀,
      (splicedTree T₂ T₁ hw₁ hs).Reachable z (Sum.inl w₁') := by
    intro z
    cases z with
    | inl v =>
      exact ((hT₂'_conn v w₁').map emb₂.toHom).mono le_sup_left
    | inr u =>
      have h1 : (splicedTree T₂ T₁ hw₁ hs).Reachable (Sum.inr u) (Sum.inr s') :=
        ((hT₁'_conn u s').map emb₁.toHom).mono le_sup_left
      have hadj_bridge : (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inr s') (Sum.inl w₁') :=
        (splicedTree_adj_iff hw₁ hs _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact h1.trans hadj_bridge.reachable
  exact (hreach_w₁' x).trans (hreach_w₁' y).symm
private def splicedToNeighbor₂ {ι₂ ι₁ : Type} (t₁ : ι₂) {t₀ : ι₁}
    (z : SplicedVert t₁ t₀) : ι₂ :=
  match z with
  | Sum.inl w => w.1
  | Sum.inr _ => t₁
private def splicedToNeighbor₁ {ι₂ ι₁ : Type} {t₁ : ι₂} (t₀ : ι₁)
    (z : SplicedVert t₁ t₀) : ι₁ :=
  match z with
  | Sum.inr w => w.1
  | Sum.inl _ => t₀
private theorem exists_spliced_neighborEquiv₂ {ι₂ ι₁ : Type} [Fintype ι₂]
    {T₂ : SimpleGraph ι₂} {T₁ : SimpleGraph ι₁}
    {t₁ w₁ : ι₂} {t₀ s : ι₁}
    (ht₁_leaf : IsLeaf T₂ t₁) (hadj_t₁w₁ : T₂.Adj t₁ w₁)
    (hT₂ : IsTernaryTree T₂) (hw₁ : w₁ ≠ t₁) (hs : s ≠ t₀) :
    ∃ e : ∀ v : {v : ι₂ // v ≠ t₁},
        {z : SplicedVert t₁ t₀ // (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inl v) z} ≃
          {w : ι₂ // T₂.Adj v.1 w},
      ∀ (v : {v : ι₂ // v ≠ t₁}) (z : SplicedVert t₁ t₀)
        (hz : (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inl v) z),
        (e v ⟨z, hz⟩).1 = splicedToNeighbor₂ t₁ z := by
  classical
  obtain ⟨_, _, ht₁_uniq⟩ := hT₂.exists_adj_of_isLeaf ht₁_leaf
  have ht₁_adj_iff : ∀ v, T₂.Adj t₁ v ↔ v = w₁ :=
    fun v ↦ ⟨fun hv ↦ (ht₁_uniq v hv).trans (ht₁_uniq w₁ hadj_t₁w₁).symm,
      fun hv ↦ hv.symm ▸ hadj_t₁w₁⟩
  let invNeighbor₂ (w : ι₂) : SplicedVert t₁ t₀ :=
    if hw : w ≠ t₁ then Sum.inl ⟨w, hw⟩ else Sum.inr ⟨s, hs⟩
  have hto₂_adj : ∀ (v : {v : ι₂ // v ≠ t₁}) (z : SplicedVert t₁ t₀),
      (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inl v) z → T₂.Adj v.1 (splicedToNeighbor₂ t₁ z) := by
    intro v z hz
    rcases (splicedTree_adj_iff hw₁ hs (Sum.inl v) z).1 hz with hG₀ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · rcases z with w | u
      · exact hG₀
      · exact hG₀.elim
    · injection h1 with hv_eq
      subst hv_eq
      subst h2
      exact hadj_t₁w₁.symm
    · cases h1
  have hinv₂_adj : ∀ (v : {v : ι₂ // v ≠ t₁}) (w : ι₂),
      T₂.Adj v.1 w → (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inl v) (invNeighbor₂ w) := by
    intro v w hw
    by_cases hwt₁ : w = t₁
    · rw [hwt₁] at hw ⊢
      have hveq : v = ⟨w₁, hw₁⟩ := Subtype.ext ((ht₁_adj_iff v.1).1 hw.symm)
      have hinv : invNeighbor₂ t₁ = Sum.inr ⟨s, hs⟩ := by simp [invNeighbor₂]
      rw [hveq, hinv]
      exact (splicedTree_adj_iff hw₁ hs _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have hinv : invNeighbor₂ w = Sum.inl ⟨w, hwt₁⟩ := by simp [invNeighbor₂, hwt₁]
      rw [hinv]
      exact (splicedTree_adj_iff hw₁ hs _ _).2 (Or.inl hw)
  refine ⟨fun v ↦
    { toFun := fun ⟨z, hz⟩ ↦ ⟨splicedToNeighbor₂ t₁ z, hto₂_adj v z hz⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨invNeighbor₂ w, hinv₂_adj v w hw⟩
      left_inv := ?_
      right_inv := ?_ }, fun _ _ _ ↦ rfl⟩
  · rintro ⟨z, hz⟩
    ext
    dsimp [splicedToNeighbor₂, invNeighbor₂]
    rcases (splicedTree_adj_iff hw₁ hs (Sum.inl v) z).1 hz with hG₀ | ⟨_, rfl⟩ | ⟨h1, _⟩
    · rcases z with w | u
      · simp [w.2]
      · exact hG₀.elim
    · simp
    · cases h1
  · rintro ⟨w, hw⟩
    ext
    dsimp [splicedToNeighbor₂, invNeighbor₂]
    by_cases hwt₁ : w ≠ t₁
    · simp [hwt₁]
    · have hweq : w = t₁ := not_ne_iff.1 hwt₁
      subst hweq
      simp
private theorem exists_spliced_neighborEquiv₁ {ι₂ ι₁ : Type} [Fintype ι₁]
    {T₂ : SimpleGraph ι₂} {T₁ : SimpleGraph ι₁}
    {t₁ w₁ : ι₂} {t₀ s : ι₁}
    (ht₀_leaf : IsLeaf T₁ t₀) (hadj_t₀s : T₁.Adj t₀ s)
    (hT₁ : IsTernaryTree T₁) (hw₁ : w₁ ≠ t₁) (hs : s ≠ t₀) :
    ∃ e : ∀ u : {u : ι₁ // u ≠ t₀},
        {z : SplicedVert t₁ t₀ // (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inr u) z} ≃
          {w : ι₁ // T₁.Adj u.1 w},
      ∀ (u : {u : ι₁ // u ≠ t₀}) (z : SplicedVert t₁ t₀)
        (hz : (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inr u) z),
        (e u ⟨z, hz⟩).1 = splicedToNeighbor₁ t₀ z := by
  classical
  obtain ⟨_, _, ht₀_uniq⟩ := hT₁.exists_adj_of_isLeaf ht₀_leaf
  have ht₀_adj_iff : ∀ u, T₁.Adj t₀ u ↔ u = s :=
    fun u ↦ ⟨fun hu ↦ (ht₀_uniq u hu).trans (ht₀_uniq s hadj_t₀s).symm,
      fun hu ↦ hu.symm ▸ hadj_t₀s⟩
  let invNeighbor₁ (w : ι₁) : SplicedVert t₁ t₀ :=
    if hw : w ≠ t₀ then Sum.inr ⟨w, hw⟩ else Sum.inl ⟨w₁, hw₁⟩
  have hto₁_adj : ∀ (u : {u : ι₁ // u ≠ t₀}) (z : SplicedVert t₁ t₀),
      (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inr u) z → T₁.Adj u.1 (splicedToNeighbor₁ t₀ z) := by
    intro u z hz
    rcases (splicedTree_adj_iff hw₁ hs (Sum.inr u) z).1 hz with hG₀ | ⟨h1, _⟩ | ⟨h1, h2⟩
    · rcases z with v | w
      · exact hG₀.elim
      · exact hG₀
    · cases h1
    · injection h1 with hu_eq
      subst hu_eq
      subst h2
      exact hadj_t₀s.symm
  have hinv₁_adj : ∀ (u : {u : ι₁ // u ≠ t₀}) (w : ι₁),
      T₁.Adj u.1 w → (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inr u) (invNeighbor₁ w) := by
    intro u w hw
    by_cases hwt₀ : w = t₀
    · rw [hwt₀] at hw ⊢
      have hueq : u = ⟨s, hs⟩ := Subtype.ext ((ht₀_adj_iff u.1).1 hw.symm)
      have hinv : invNeighbor₁ t₀ = Sum.inl ⟨w₁, hw₁⟩ := by simp [invNeighbor₁]
      rw [hueq, hinv]
      exact (splicedTree_adj_iff hw₁ hs _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · have hinv : invNeighbor₁ w = Sum.inr ⟨w, hwt₀⟩ := by simp [invNeighbor₁, hwt₀]
      rw [hinv]
      exact (splicedTree_adj_iff hw₁ hs _ _).2 (Or.inl hw)
  refine ⟨fun u ↦
    { toFun := fun ⟨z, hz⟩ ↦ ⟨splicedToNeighbor₁ t₀ z, hto₁_adj u z hz⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨invNeighbor₁ w, hinv₁_adj u w hw⟩
      left_inv := ?_
      right_inv := ?_ }, fun _ _ _ ↦ rfl⟩
  · rintro ⟨z, hz⟩
    ext
    dsimp [splicedToNeighbor₁, invNeighbor₁]
    rcases (splicedTree_adj_iff hw₁ hs (Sum.inr u) z).1 hz with hG₀ | ⟨h1, _⟩ | ⟨_, rfl⟩
    · rcases z with v | w
      · exact hG₀.elim
      · simp [w.2]
    · cases h1
    · simp
  · rintro ⟨w, hw⟩
    ext
    dsimp [splicedToNeighbor₁, invNeighbor₁]
    by_cases hwt₀ : w ≠ t₀
    · simp [hwt₀]
    · have hweq : w = t₀ := not_ne_iff.1 hwt₀
      subst hweq
      simp
private theorem card_subtype_ne_add_one {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  have h := Fintype.card_subtype_compl (fun x : α ↦ x = a)
  have h1 : Fintype.card {x : α // x = a} = 1 := Fintype.card_unique
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
  change Fintype.card {x : α // x ≠ a} = Fintype.card α - Fintype.card {x : α // x = a} at h
  omega
private theorem splicedTree_isTernaryTree {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁]
    [DecidableEq ι₂] [DecidableEq ι₁]
    {T₂ : SimpleGraph ι₂} {T₁ : SimpleGraph ι₁}
    (hT₂ : IsTernaryTree T₂) (hT₁ : IsTernaryTree T₁)
    {t₁ w₁ : ι₂} {t₀ s : ι₁}
    (ht₁_leaf : IsLeaf T₂ t₁) (ht₀_leaf : IsLeaf T₁ t₀)
    (hw₁ : w₁ ≠ t₁) (hs : s ≠ t₀)
    (hneigh₂ : ∀ v : {v : ι₂ // v ≠ t₁},
      {z : SplicedVert t₁ t₀ // (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inl v) z} ≃
        {w : ι₂ // T₂.Adj v.1 w})
    (hneigh₁ : ∀ u : {u : ι₁ // u ≠ t₀},
      {z : SplicedVert t₁ t₀ // (splicedTree T₂ T₁ hw₁ hs).Adj (Sum.inr u) z} ≃
        {w : ι₁ // T₁.Adj u.1 w}) :
    IsTernaryTree (splicedTree T₂ T₁ hw₁ hs) := by
  classical
  let T' := splicedTree T₂ T₁ hw₁ hs
  have hdeg_inl : ∀ v : {v : ι₂ // v ≠ t₁}, T'.degree (Sum.inl v) = T₂.degree v.1 := fun v ↦
    degree_eq_of_neighborEquiv (hneigh₂ v)
  have hdeg_inr : ∀ u : {u : ι₁ // u ≠ t₀}, T'.degree (Sum.inr u) = T₁.degree u.1 := fun u ↦
    degree_eq_of_neighborEquiv (hneigh₁ u)
  have hT'_tree : T'.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨splicedTree_connected hT₂ hT₁ ht₁_leaf ht₀_leaf hw₁ hs, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← T'.edgeFinset_card,
      Fintype.card_sum]
    have hsum_T' : ∑ x : SplicedVert t₁ t₀, T'.degree x = 2 * T'.edgeFinset.card :=
      T'.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun v _ ↦ hdeg_inl v,
      Finset.sum_congr rfl fun u _ ↦ hdeg_inr u] at hsum_T'
    have hsum₂ : (∑ v : {v : ι₂ // v ≠ t₁}, T₂.degree v.1) + T₂.degree t₁ =
        2 * T₂.edgeFinset.card := by
      rw [← T₂.sum_degrees_eq_twice_card_edges,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ t₁)]
      congr 1
      refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ Finset.mem_erase.2 ⟨v.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.1 hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum₁ : (∑ u : {u : ι₁ // u ≠ t₀}, T₁.degree u.1) + T₁.degree t₀ =
        2 * T₁.edgeFinset.card := by
      rw [← T₁.sum_degrees_eq_twice_card_edges,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ t₀)]
      congr 1
      refine Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ Finset.mem_erase.2 ⟨u.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, (Finset.mem_erase.1 hu).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hdeg_t₁ : T₂.degree t₁ = 1 := hT₂.degree_eq_one_of_isLeaf ht₁_leaf
    have hdeg_t₀ : T₁.degree t₀ = 1 := hT₁.degree_eq_one_of_isLeaf ht₀_leaf
    have hcard_V₂ : Fintype.card {v : ι₂ // v ≠ t₁} + 1 = Fintype.card ι₂ :=
      card_subtype_ne_add_one t₁
    have hcard_V₁ : Fintype.card {u : ι₁ // u ≠ t₀} + 1 = Fintype.card ι₁ :=
      card_subtype_ne_add_one t₀
    have he₂ := hT₂.isTree.card_edgeFinset
    have he₁ := hT₁.isTree.card_edgeFinset
    clear * - hsum_T' hsum₂ hsum₁ hdeg_t₁ hdeg_t₀ hcard_V₂ hcard_V₁ he₂ he₁
    omega
  refine ⟨hT'_tree, fun x ↦ ?_⟩
  cases x with
  | inl v =>
    rw [hdeg_inl v]
    exact hT₂.degree_eq_one_or_three v.1
  | inr u =>
    rw [hdeg_inr u]
    exact hT₁.degree_eq_one_or_three u.1
theorem exists_spliced_treeLabelling {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {E X : Set β} {κ : Set β → ℤ} {𝒜 𝒜₁ 𝒜₂ : Set (Set β)}
    {T₁ : SimpleGraph ι₁} {α₁ : ι₁ → Sym2 ι₁ → Set β}
    {T₂ : SimpleGraph ι₂} {α₂ : ι₂ → Sym2 ι₂ → Set β}
    (h𝒜_sub : 𝒜 ⊆ 𝒜₂)
    (hα₁ : IsTreeLabelling E κ 𝒜₁ T₁ α₁) (hα₂ : IsTreeLabelling E κ 𝒜₂ T₂ α₂)
    {t₀ s : ι₁} (ht₀_leaf : IsLeaf T₁ t₀) (hadj_t₀s : T₁.Adj t₀ s)
    (hs_not_leaf : ¬ IsLeaf T₁ s) (hα₁_s : α₁ s s(s, t₀) = X)
    (ht₀_only_bad : ∀ u e, IsTreeIncidence T₁ u e → IsLeaf T₁ u → u ≠ t₀ →
      α₁ u e = E ∨ ∃ A ∈ 𝒜, α₁ u e ∪ A = E)
    {t₁ w₁ : ι₂} (ht₁_leaf : IsLeaf T₂ t₁) (hadj_t₁w₁ : T₂.Adj t₁ w₁)
    (ht₁_bad : ¬ (α₂ t₁ s(t₁, w₁) = E ∨ ∃ A ∈ 𝒜, α₂ t₁ s(t₁, w₁) ∪ A = E))
    (hX_sub : X ⊆ α₂ t₁ s(t₁, w₁)) :
    ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (α' : ι' → Sym2 ι' → Set β),
      IsTreeLabelling E κ 𝒜₂ T' α' ∧
      {u' : ι' | IsLeaf T' u' ∧
        ∃ e', IsTreeIncidence T' u' e' ∧ ¬ (α' u' e' = E ∨ ∃ A ∈ 𝒜, α' u' e' ∪ A = E)}.ncard <
      {u : ι₂ | IsLeaf T₂ u ∧
        ∃ e, IsTreeIncidence T₂ u e ∧ ¬ (α₂ u e = E ∨ ∃ A ∈ 𝒜, α₂ u e ∪ A = E)}.ncard := by
  classical
  have hT₁ := hα₁.isTernaryTree
  have hT₂ := hα₂.isTernaryTree
  have hw₁ : w₁ ≠ t₁ := hadj_t₁w₁.ne.symm
  have hs : s ≠ t₀ := hadj_t₀s.ne.symm
  let w₁' : {v : ι₂ // v ≠ t₁} := ⟨w₁, hw₁⟩
  let s' : {u : ι₁ // u ≠ t₀} := ⟨s, hs⟩
  let T' := splicedTree T₂ T₁ hw₁ hs
  obtain ⟨hneigh₂, hneigh₂_val⟩ :=
    exists_spliced_neighborEquiv₂ ht₁_leaf hadj_t₁w₁ hT₂ hw₁ hs
  obtain ⟨hneigh₁, hneigh₁_val⟩ :=
    exists_spliced_neighborEquiv₁ ht₀_leaf hadj_t₀s hT₁ hw₁ hs
  have hT'_ternary : IsTernaryTree T' :=
    splicedTree_isTernaryTree hT₂ hT₁ ht₁_leaf ht₀_leaf hw₁ hs hneigh₂ hneigh₁
  let α' (x : SplicedVert t₁ t₀) (e : Sym2 (SplicedVert t₁ t₀)) : Set β :=
    match x with
    | Sum.inl v =>
      if e = s(Sum.inl w₁', Sum.inr s') then α₂ w₁ s(w₁, t₁)
      else α₂ v.1 (Sym2.map (splicedToNeighbor₂ t₁) e)
    | Sum.inr u =>
      if e = s(Sum.inl w₁', Sum.inr s') then α₂ t₁ s(t₁, w₁)
      else α₁ u.1 (Sym2.map (splicedToNeighbor₁ t₀) e)
  have hα'_inl : ∀ (v : {v : ι₂ // v ≠ t₁}) (z : SplicedVert t₁ t₀)
      (hz : T'.Adj (Sum.inl v) z),
      α' (Sum.inl v) s(Sum.inl v, z) = α₂ v.1 s(v.1, (hneigh₂ v ⟨z, hz⟩).1) := by
    intro v z hz
    rw [hneigh₂_val v z hz]
    rcases (splicedTree_adj_iff hw₁ hs (Sum.inl v) z).1 hz with hG₀ | ⟨h1, rfl⟩ | ⟨h1, _⟩
    · rcases z with w | u
      · have hne_br : s(Sum.inl v, Sum.inl w) ≠ s(Sum.inl w₁', Sum.inr s') := by
          intro heq
          rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
        simp only [α', splicedToNeighbor₂, hne_br, ↓reduceIte]
        rfl
      · exact hG₀.elim
    · injection h1 with hv_eq
      subst hv_eq
      simp [α', splicedToNeighbor₂, w₁']
    · cases h1
  have hα'_inr_ne : ∀ (u w : {u : ι₁ // u ≠ t₀}),
      α' (Sum.inr u) s(Sum.inr u, Sum.inr w) = α₁ u.1 s(u.1, w.1) := by
    intro u w
    have hne_br : s(Sum.inr u, Sum.inr w) ≠ s(Sum.inl w₁', Sum.inr s') := by
      intro heq
      rcases Sym2.eq_iff.1 heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
    simp only [α', splicedToNeighbor₁, hne_br, ↓reduceIte]
    rfl
  have hα'_inr_sub : ∀ (u : {u : ι₁ // u ≠ t₀}) (z : SplicedVert t₁ t₀)
      (hz : T'.Adj (Sum.inr u) z),
      α₁ u.1 s(u.1, (hneigh₁ u ⟨z, hz⟩).1) ⊆ α' (Sum.inr u) s(Sum.inr u, z) ∧
      IsEfficient E κ (α' (Sum.inr u) s(Sum.inr u, z)) := by
    intro u z hz
    rw [hneigh₁_val u z hz]
    rcases (splicedTree_adj_iff hw₁ hs (Sum.inr u) z).1 hz with hG₀ | ⟨h1, _⟩ | ⟨h1, rfl⟩
    · rcases z with v | w
      · exact hG₀.elim
      · rw [hα'_inr_ne u w]
        exact ⟨subset_rfl, hα₁.isEfficient (isTreeIncidence_iff_adj.2 hG₀)⟩
    · cases h1
    · injection h1 with hu_eq
      subst hu_eq
      have hswap : s(Sum.inr s', Sum.inl w₁') = s(Sum.inl w₁', Sum.inr s') := Sym2.eq_swap
      have hval : α' (Sum.inr s') s(Sum.inr s', Sum.inl w₁') = α₂ t₁ s(t₁, w₁) := by
        simp [α', hswap]
      rw [hval]
      refine ⟨?_, hα₂.isEfficient (isTreeIncidence_iff_adj.2 hadj_t₁w₁)⟩
      change α₁ s s(s, t₀) ⊆ α₂ t₁ s(t₁, w₁)
      rwa [hα₁_s]
  have htree_lab' : IsTreeLabelling E κ 𝒜₂ T' α' := by
    refine ⟨hT'_ternary, ?_, ?_, ?_, ?_⟩
    · intro x e he
      obtain ⟨z, hz, rfl⟩ := isTreeIncidence_iff_exists_adj.1 he
      cases x with
      | inl v =>
        rw [hα'_inl v z hz]
        exact hα₂.isEfficient (isTreeIncidence_iff_adj.2 (hneigh₂ v ⟨z, hz⟩).2)
      | inr u =>
        exact (hα'_inr_sub u z hz).2
    · intro x y hxy
      rcases (splicedTree_adj_iff hw₁ hs x y).1 hxy with hG₀ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases x with u | u <;> rcases y with v | v
        · have hne_br : s(Sum.inl u, Sum.inl v) ≠ s(Sum.inl w₁', Sum.inr s') := by
            intro heq
            rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          simp only [α', splicedToNeighbor₂, hne_br, ↓reduceIte]
          exact hα₂.compl_eq hG₀
        · exact hG₀.elim
        · exact hG₀.elim
        · have hne_br : s(Sum.inr u, Sum.inr v) ≠ s(Sum.inl w₁', Sum.inr s') := by
            intro heq
            rcases Sym2.eq_iff.1 heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
          simp only [α', splicedToNeighbor₁, hne_br, ↓reduceIte]
          exact hα₁.compl_eq hG₀
      · simp only [α', w₁', s', ↓reduceIte]
        rw [Sym2.eq_swap (a := t₁)]
        exact hα₂.compl_eq hadj_t₁w₁.symm
      · have hswap : s(Sum.inr s', Sum.inl w₁') = s(Sum.inl w₁', Sum.inr s') := Sym2.eq_swap
        simp only [α', w₁', s', hswap, ↓reduceIte]
        rw [Sym2.eq_swap (a := w₁)]
        exact hα₂.compl_eq hadj_t₁w₁
    · intro x e he hleaf'
      obtain ⟨z, hz, rfl⟩ := isTreeIncidence_iff_exists_adj.1 he
      cases x with
      | inl v =>
        rw [hα'_inl v z hz]
        have hleaf_v : IsLeaf T₂ v.1 := (isLeaf_iff_of_neighborEquiv (hneigh₂ v)).1 hleaf'
        exact hα₂.leaf_eq_or_union_eq
          (isTreeIncidence_iff_adj.2 (hneigh₂ v ⟨z, hz⟩).2) hleaf_v
      | inr u =>
        have hleaf_u : IsLeaf T₁ u.1 := (isLeaf_iff_of_neighborEquiv (hneigh₁ u)).1 hleaf'
        have hu_ne_s : u.1 ≠ s := fun h ↦ hs_not_leaf (h ▸ hleaf_u)
        rcases (splicedTree_adj_iff hw₁ hs (Sum.inr u) z).1 hz with hG₀ | ⟨h1, _⟩ | ⟨h1, _⟩
        · rcases z with v | w
          · exact hG₀.elim
          · rw [hα'_inr_ne u w]
            rcases ht₀_only_bad u.1 s(u.1, w.1) (isTreeIncidence_iff_adj.2 hG₀) hleaf_u u.2 with
              heq | ⟨A, hA𝒜, hunion⟩
            · exact Or.inl heq
            · exact Or.inr ⟨A, h𝒜_sub hA𝒜, hunion⟩
        · cases h1
        · injection h1 with hu_eq
          exact (hu_ne_s (congrArg Subtype.val hu_eq)).elim
    · intro x f₁ f₂ f₃ hf₁ hf₂ hf₃ h12 h13 h23
      cases x with
      | inl v =>
        exact degree_three_union_eq_of_neighborEquiv hα₂ (hneigh₂ v)
          (fun z hz ↦ (hα'_inl v z hz).symm.subset)
          (fun z hz ↦ by
            rw [hα'_inl v z hz]
            exact hα₂.subset_of_inc (isTreeIncidence_iff_adj.2 (hneigh₂ v ⟨z, hz⟩).2))
          hf₁ hf₂ hf₃ h12 h13 h23
      | inr u =>
        exact degree_three_union_eq_of_neighborEquiv hα₁ (hneigh₁ u)
          (fun z hz ↦ (hα'_inr_sub u z hz).1)
          (fun z hz ↦ (hα'_inr_sub u z hz).2.1)
          hf₁ hf₂ hf₃ h12 h13 h23
  let B' : Set (SplicedVert t₁ t₀) :=
    {u' : SplicedVert t₁ t₀ | IsLeaf T' u' ∧
      ∃ e', IsTreeIncidence T' u' e' ∧ ¬ (α' u' e' = E ∨ ∃ A ∈ 𝒜, α' u' e' ∪ A = E)}
  let B₂ : Set ι₂ :=
    {u : ι₂ | IsLeaf T₂ u ∧
      ∃ e, IsTreeIncidence T₂ u e ∧ ¬ (α₂ u e = E ∨ ∃ A ∈ 𝒜, α₂ u e ∪ A = E)}
  let ψ : ι₂ → SplicedVert t₁ t₀ := fun v ↦ if hv : v ≠ t₁ then Sum.inl ⟨v, hv⟩ else Sum.inr s'
  have hB'_sub : B' ⊆ ψ '' (B₂ \ {t₁}) := by
    rintro x ⟨hleaf_x, e', he', hbad'⟩
    obtain ⟨z, hz, rfl⟩ := isTreeIncidence_iff_exists_adj.1 he'
    cases x with
    | inl v =>
      have hleaf_v : IsLeaf T₂ v.1 := (isLeaf_iff_of_neighborEquiv (hneigh₂ v)).1 hleaf_x
      rw [hα'_inl v z hz] at hbad'
      have hinc_v : IsTreeIncidence T₂ v.1 s(v.1, (hneigh₂ v ⟨z, hz⟩).1) :=
        isTreeIncidence_iff_adj.2 (hneigh₂ v ⟨z, hz⟩).2
      refine ⟨v.1, ⟨⟨hleaf_v, _, hinc_v, hbad'⟩, v.2⟩, ?_⟩
      simp [ψ, v.2]
    | inr u =>
      exfalso
      have hleaf_u : IsLeaf T₁ u.1 := (isLeaf_iff_of_neighborEquiv (hneigh₁ u)).1 hleaf_x
      have hu_ne_s : u.1 ≠ s := fun h ↦ hs_not_leaf (h ▸ hleaf_u)
      rcases (splicedTree_adj_iff hw₁ hs (Sum.inr u) z).1 hz with hG₀ | ⟨h1, _⟩ | ⟨h1, _⟩
      · rcases z with v | w
        · exact hG₀.elim
        · rw [hα'_inr_ne u w] at hbad'
          exact hbad' (ht₀_only_bad u.1 s(u.1, w.1) (isTreeIncidence_iff_adj.2 hG₀) hleaf_u u.2)
      · cases h1
      · injection h1 with hu_eq
        exact hu_ne_s (congrArg Subtype.val hu_eq)
  have ht₁_mem_B₂ : t₁ ∈ B₂ :=
    ⟨ht₁_leaf, s(t₁, w₁), isTreeIncidence_iff_adj.2 hadj_t₁w₁, ht₁_bad⟩
  have hncard_lt : B'.ncard < B₂.ncard := by
    have h1 : B'.ncard ≤ (ψ '' (B₂ \ {t₁})).ncard :=
      Set.ncard_le_ncard hB'_sub (Set.toFinite _)
    have h2 : (ψ '' (B₂ \ {t₁})).ncard ≤ (B₂ \ {t₁}).ncard :=
      Set.ncard_image_le (Set.toFinite _)
    have h3 : (B₂ \ {t₁}).ncard < B₂.ncard :=
      Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.2 ht₁_mem_B₂) (Set.toFinite _)
    exact (h1.trans h2).trans_lt h3
  exact ⟨SplicedVert t₁ t₀, inferInstance, T', α', htree_lab', hncard_lt⟩
end GraphMinor.GM10
end
section
namespace GraphMinor.GM10
open SimpleGraph
variable {β : Type} {ι : Type}
def uncoveredEfficientSets (E : Set β) (κ : Set β → ℤ) (𝒜 : Set (Set β)) : Set (Set β) :=
  {X : Set β | IsEfficient E κ X ∧ (∀ A ∈ 𝒜, ¬ X ⊆ A) ∧ (∀ A ∈ 𝒜, ¬ E \ X ⊆ A)}
theorem uncoveredEfficientSets_finite {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    (hE : E.Finite) : (uncoveredEfficientSets E κ 𝒜).Finite :=
  hE.finite_subsets.subset fun _ hX ↦ hX.1.1
theorem uncoveredEfficientSets_anti {E : Set β} {κ : Set β → ℤ} {𝒜₁ 𝒜₂ : Set (Set β)}
    (hsub : 𝒜₁ ⊆ 𝒜₂) :
    uncoveredEfficientSets E κ 𝒜₂ ⊆ uncoveredEfficientSets E κ 𝒜₁ :=
  fun _ ⟨heff, h1, h2⟩ ↦ ⟨heff, fun A hA ↦ h1 A (hsub hA), fun A hA ↦ h2 A (hsub hA)⟩
theorem notMem_uncoveredEfficientSets_insert_left {E X : Set β} {κ : Set β → ℤ}
    {𝒜 : Set (Set β)} :
    X ∉ uncoveredEfficientSets E κ (insert X 𝒜) :=
  fun ⟨_, h1, _⟩ ↦ h1 X (Set.mem_insert X 𝒜) subset_rfl
theorem notMem_uncoveredEfficientSets_insert_right {E X : Set β} {κ : Set β → ℤ}
    {𝒜 : Set (Set β)} :
    X ∉ uncoveredEfficientSets E κ (insert (E \ X) 𝒜) :=
  fun ⟨_, _, h2⟩ ↦ h2 (E \ X) (Set.mem_insert (E \ X) 𝒜) subset_rfl
private theorem exists_treeLabelling_of_unique_bad_leaf {ι₁ : Type} [Fintype ι₁]
    {E X : Set β} {κ : Set β → ℤ} {𝒜 𝒜₁ : Set (Set β)}
    {T₁ : SimpleGraph ι₁} {α₁ : ι₁ → Sym2 ι₁ → Set β}
    (hα₁ : IsTreeLabelling E κ 𝒜₁ T₁ α₁)
    {t₀ s : ι₁} (ht₀_leaf : IsLeaf T₁ t₀) (hadj_t₀s : T₁.Adj t₀ s)
    (hs_not_leaf : ¬ IsLeaf T₁ s) (hα₁_s : α₁ s s(s, t₀) = X)
    (hX_sub_E : X ⊆ E)
    (ht₀_only_bad : ∀ u e, IsTreeIncidence T₁ u e → IsLeaf T₁ u → u ≠ t₀ →
      α₁ u e = E ∨ ∃ A ∈ 𝒜, α₁ u e ∪ A = E) :
    ∀ (k : ℕ) (ι₂ : Type) [Fintype ι₂] (T₂ : SimpleGraph ι₂) (α₂ : ι₂ → Sym2 ι₂ → Set β),
      IsTreeLabelling E κ (insert (E \ X) 𝒜) T₂ α₂ →
      {u : ι₂ | IsLeaf T₂ u ∧
        ∃ e, IsTreeIncidence T₂ u e ∧ ¬ (α₂ u e = E ∨ ∃ A ∈ 𝒜, α₂ u e ∪ A = E)}.ncard = k →
      ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (α' : ι' → Sym2 ι' → Set β),
        IsTreeLabelling E κ 𝒜 T' α' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ι₂ _ T₂ α₂ hα₂ hcard
    let B₂ : Set ι₂ :=
      {u : ι₂ | IsLeaf T₂ u ∧
        ∃ e, IsTreeIncidence T₂ u e ∧ ¬ (α₂ u e = E ∨ ∃ A ∈ 𝒜, α₂ u e ∪ A = E)}
    by_cases hB₂ : B₂.Nonempty
    · obtain ⟨t₁, ht₁_leaf, e₁, he₁_inc, ht₁_bad⟩ := hB₂
      obtain ⟨w₁, hadj_t₁w₁, rfl⟩ := isTreeIncidence_iff_exists_adj.1 he₁_inc
      have hX_sub : X ⊆ α₂ t₁ s(t₁, w₁) := by
        rcases hα₂.leaf_eq_or_union_eq (isTreeIncidence_iff_adj.2 hadj_t₁w₁) ht₁_leaf with
          heq | ⟨A, hA_mem, hunion⟩
        · exact (ht₁_bad (Or.inl heq)).elim
        · rcases Set.mem_insert_iff.1 hA_mem with rfl | hA𝒜
          · intro x hx
            have hxE : x ∈ α₂ t₁ s(t₁, w₁) ∪ (E \ X) := hunion.symm ▸ hX_sub_E hx
            rcases hxE with hx1 | ⟨_, hx2⟩
            · exact hx1
            · exact (hx2 hx).elim
          · exact (ht₁_bad (Or.inr ⟨A, hA𝒜, hunion⟩)).elim
      obtain ⟨ι', hfin', T', α', hα', hlt⟩ :=
        exists_spliced_treeLabelling (Set.subset_insert (E \ X) 𝒜) hα₁ hα₂
          ht₀_leaf hadj_t₀s hs_not_leaf hα₁_s ht₀_only_bad
          ht₁_leaf hadj_t₁w₁ ht₁_bad hX_sub
      rw [hcard] at hlt
      exact @ih _ hlt ι' hfin' T' α' hα' rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hB₂
      refine ⟨ι₂, inferInstance, T₂, α₂, hα₂.isTernaryTree, hα₂.isEfficient, hα₂.compl_eq,
        ?_, hα₂.degree_three_union_eq⟩
      intro u e he hleaf
      by_contra hbad
      have hu_mem : u ∈ B₂ := ⟨hleaf, e, he, hbad⟩
      rw [hB₂] at hu_mem
      exact hu_mem
theorem theorem_3_4_proof {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    (hE : E.Finite) (hκ : IsConnectivityFunction E κ)
    (h𝒜 : ∀ A ∈ 𝒜, IsEfficient E κ A)
    (hno_bias : ¬ ∃ ℬ, BiasExtends E κ 𝒜 ℬ) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
      IsExactTreeLabelling E κ 𝒜 T α := by
  classical
  suffices ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
      IsTreeLabelling E κ 𝒜 T α by
    obtain ⟨ι, _, T, α, hα⟩ := this
    obtain ⟨α', hα'⟩ := theorem_3_2_proof hE hκ hα
    exact ⟨ι, inferInstance, T, α', hα'⟩
  by_cases hE_empty : E = ∅
  · by_cases heff_empty : IsEfficient E κ ∅
    · exact exists_isTreeLabelling_of_empty hE_empty heff_empty
    · exfalso
      apply hno_bias
      refine ⟨∅, ⟨fun B (hB : B ∈ (∅ : Set (Set β))) ↦ hB.elim, ?_, ?_⟩, ?_⟩
      · intro X hX
        have hX_eq : X = ∅ := Set.subset_eq_empty hX.1 hE_empty
        exact (heff_empty (hX_eq ▸ hX)).elim
      · intro X₁ _ _ (hX₁ : X₁ ∈ (∅ : Set (Set β))) _ _
        exact hX₁.elim
      · intro A hA
        have hA_eq : A = ∅ := Set.subset_eq_empty (h𝒜 A hA).1 hE_empty
        exact (heff_empty (hA_eq ▸ h𝒜 A hA)).elim
  have hE_ne : E.Nonempty := Set.nonempty_iff_ne_empty.2 hE_empty
  have hmain : ∀ (N : ℕ) (𝒜 : Set (Set β)),
      (∀ A ∈ 𝒜, IsEfficient E κ A) →
      (¬ ∃ ℬ, BiasExtends E κ 𝒜 ℬ) →
      (uncoveredEfficientSets E κ 𝒜).ncard = N →
      ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
        IsTreeLabelling E κ 𝒜 T α := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro 𝒜 h𝒜 hno_bias hcard
      have h𝒜_ne : 𝒜.Nonempty := by
        by_contra h𝒜_empty
        rw [Set.not_nonempty_iff_eq_empty] at h𝒜_empty
        obtain ⟨x₀, hx₀⟩ := hE_ne
        apply hno_bias
        let ℬ : Set (Set β) := {B : Set β | IsEfficient E κ B ∧ x₀ ∉ B}
        refine ⟨ℬ, ⟨fun B hB ↦ hB.1, ?_, ?_⟩, ?_⟩
        · intro X hX
          by_cases hxX : x₀ ∈ X
          · right
            exact ⟨hX.compl hκ, fun h ↦ h.2 hxX⟩
          · left
            exact ⟨hX, hxX⟩
        · intro X₁ X₂ X₃ h₁ h₂ h₃ hunion
          have hx_mem : x₀ ∈ X₁ ∪ X₂ ∪ X₃ := hunion.symm ▸ hx₀
          rcases hx_mem with (hx₁ | hx₂) | hx₃
          · exact h₁.2 hx₁
          · exact h₂.2 hx₂
          · exact h₃.2 hx₃
        · rw [h𝒜_empty]
          exact Set.empty_subset _
      by_cases hU_ne : (uncoveredEfficientSets E κ 𝒜).Nonempty
      · 
        obtain ⟨X, hX_min⟩ := (uncoveredEfficientSets_finite hE).exists_minimal hU_ne
        have hX_mem : X ∈ uncoveredEfficientSets E κ 𝒜 := hX_min.prop
        have hX_eff : IsEfficient E κ X := hX_mem.1
        have hX_not_sub : ∀ A ∈ 𝒜, ¬ X ⊆ A := hX_mem.2.1
        have hX_compl_not_sub : ∀ A ∈ 𝒜, ¬ E \ X ⊆ A := hX_mem.2.2
        obtain ⟨A₀, hA₀⟩ := h𝒜_ne
        have hX_ne : X.Nonempty := by
          by_contra hX_emp
          rw [Set.not_nonempty_iff_eq_empty] at hX_emp
          exact hX_not_sub A₀ hA₀ (hX_emp ▸ Set.empty_subset A₀)
        let 𝒜₁ : Set (Set β) := insert X 𝒜
        let 𝒜₂ : Set (Set β) := insert (E \ X) 𝒜
        have h𝒜₁_eff : ∀ A ∈ 𝒜₁, IsEfficient E κ A := by
          rintro A (rfl | hA)
          · exact hX_eff
          · exact h𝒜 A hA
        have h𝒜₂_eff : ∀ A ∈ 𝒜₂, IsEfficient E κ A := by
          rintro A (rfl | hA)
          · exact hX_eff.compl hκ
          · exact h𝒜 A hA
        have hno_bias₁ : ¬ ∃ ℬ, BiasExtends E κ 𝒜₁ ℬ := by
          rintro ⟨ℬ, hbias, hsub⟩
          exact hno_bias ⟨ℬ, hbias, Set.Subset.trans (Set.subset_insert X 𝒜) hsub⟩
        have hno_bias₂ : ¬ ∃ ℬ, BiasExtends E κ 𝒜₂ ℬ := by
          rintro ⟨ℬ, hbias, hsub⟩
          exact hno_bias ⟨ℬ, hbias, Set.Subset.trans (Set.subset_insert (E \ X) 𝒜) hsub⟩
        have hlt₁ : (uncoveredEfficientSets E κ 𝒜₁).ncard < N := by
          rw [← hcard]
          refine Set.ncard_lt_ncard ⟨uncoveredEfficientSets_anti (Set.subset_insert X 𝒜), ?_⟩
            (uncoveredEfficientSets_finite hE)
          intro hsub
          exact notMem_uncoveredEfficientSets_insert_left (hsub hX_mem)
        have hlt₂ : (uncoveredEfficientSets E κ 𝒜₂).ncard < N := by
          rw [← hcard]
          refine Set.ncard_lt_ncard ⟨uncoveredEfficientSets_anti (Set.subset_insert (E \ X) 𝒜), ?_⟩
            (uncoveredEfficientSets_finite hE)
          intro hsub
          exact notMem_uncoveredEfficientSets_insert_right (hsub hX_mem)
        obtain ⟨ι₁, _, T₁, α₁₀, hα₁₀⟩ := ih _ hlt₁ 𝒜₁ h𝒜₁_eff hno_bias₁ rfl
        obtain ⟨α₁, hα₁⟩ := theorem_3_2_proof hE hκ hα₁₀
        obtain ⟨ι₂, _, T₂, α₂, hα₂⟩ := ih _ hlt₂ 𝒜₂ h𝒜₂_eff hno_bias₂ rfl
        have hbad₁_eq_X : ∀ u e, IsTreeIncidence T₁ u e → IsLeaf T₁ u →
            ¬ (α₁ u e = E ∨ ∃ A ∈ 𝒜, α₁ u e ∪ A = E) → E \ α₁ u e = X := by
          intro u e he hleaf hbad
          have h_union_X : α₁ u e ∪ X = E := by
            rcases hα₁.isTreeLabelling.leaf_eq_or_union_eq he hleaf with heq | ⟨A, hA_mem, hunion⟩
            · exact (hbad (Or.inl heq)).elim
            · rcases Set.mem_insert_iff.1 hA_mem with rfl | hA𝒜
              · exact hunion
              · exact (hbad (Or.inr ⟨A, hA𝒜, hunion⟩)).elim
          let Y := E \ α₁ u e
          have hY_sub_X : Y ⊆ X := by
            rintro y ⟨hyE, hy_not⟩
            have hy_mem : y ∈ α₁ u e ∪ X := h_union_X.symm ▸ hyE
            exact hy_mem.resolve_left hy_not
          have hY_eff : IsEfficient E κ Y :=
            (hα₁.isTreeLabelling.isEfficient he).compl hκ
          have hY_not_sub : ∀ A ∈ 𝒜, ¬ Y ⊆ A := by
            intro A hA hYA
            apply hbad
            right
            refine ⟨A, hA, Set.Subset.antisymm
              (Set.union_subset (hα₁.isTreeLabelling.subset_of_inc he) (h𝒜 A hA).1) ?_⟩
            intro y hyE
            by_cases hyα : y ∈ α₁ u e
            · exact Or.inl hyα
            · exact Or.inr (hYA ⟨hyE, hyα⟩)
          have hY_compl_not_sub : ∀ A ∈ 𝒜, ¬ E \ Y ⊆ A := by
            intro A hA hEYA
            apply hX_compl_not_sub A hA
            intro y ⟨hyE, hyX⟩
            apply hEYA
            exact ⟨hyE, fun hyY ↦ hyX (hY_sub_X hyY)⟩
          have hY_mem : Y ∈ uncoveredEfficientSets E κ 𝒜 :=
            ⟨hY_eff, hY_not_sub, hY_compl_not_sub⟩
          exact Set.Subset.antisymm hY_sub_X (hX_min.le_of_le hY_mem hY_sub_X)
        by_cases hex_bad₁ : ∃ t₀ e₀, IsTreeIncidence T₁ t₀ e₀ ∧ IsLeaf T₁ t₀ ∧
            ¬ (α₁ t₀ e₀ = E ∨ ∃ A ∈ 𝒜, α₁ t₀ e₀ ∪ A = E)
        · obtain ⟨t₀, e₀, he₀, ht₀_leaf, ht₀_bad⟩ := hex_bad₁
          obtain ⟨s, hadj_t₀s, rfl⟩ := isTreeIncidence_iff_exists_adj.1 he₀
          have hα₁_t₀_compl : E \ α₁ t₀ s(t₀, s) = X :=
            hbad₁_eq_X t₀ s(t₀, s) (isTreeIncidence_iff_adj.2 hadj_t₀s) ht₀_leaf ht₀_bad
          have hα₁_s : α₁ s s(s, t₀) = X := by
            rw [hα₁.isTreeLabelling.compl_eq hadj_t₀s.symm, Sym2.eq_swap, hα₁_t₀_compl]
          have ht₀_only_bad : ∀ u e, IsTreeIncidence T₁ u e → IsLeaf T₁ u → u ≠ t₀ →
              α₁ u e = E ∨ ∃ A ∈ 𝒜, α₁ u e ∪ A = E := by
            intro u e he hleaf hu_ne
            by_contra hu_bad
            have hu_compl : E \ α₁ u e = X := hbad₁_eq_X u e he hleaf hu_bad
            have hT₁_conn_compl : (T₁.induce {t₀}ᶜ).Connected :=
              hα₁.isTreeLabelling.isTernaryTree.isTree.connected.induce_compl_singleton_of_degree_eq_one
                (hα₁.isTreeLabelling.isTernaryTree.degree_eq_one_of_isLeaf ht₀_leaf)
            let s' : ({t₀}ᶜ : Set ι₁) := ⟨s, hadj_t₀s.ne.symm⟩
            let u' : ({t₀}ᶜ : Set ι₁) := ⟨u, hu_ne⟩
            obtain ⟨p', hp'⟩ := hT₁_conn_compl.exists_isPath s' u'
            have hp_not_edge : s(s, t₀) ∉ (p'.map (Embedding.induce {t₀}ᶜ).toHom).edges := by
              intro hmem
              have ht₀_mem : t₀ ∈ (p'.map (Embedding.induce {t₀}ᶜ).toHom).support :=
                Walk.mem_support_of_mem_edges hmem (Sym2.mem_mk_right s t₀)
              rw [Walk.support_map] at ht₀_mem
              obtain ⟨z', _, hz'_eq⟩ := List.mem_map.1 ht₀_mem
              exact z'.2 hz'_eq
            have hreach_del : (T₁.deleteEdges {s(s, t₀)}).Reachable s u :=
              ⟨(p'.map (Embedding.induce {t₀}ᶜ).toHom).toDeleteEdges {s(s, t₀)}
                (fun e he ↦ by simp only [Set.mem_singleton_iff]; rintro rfl; exact hp_not_edge he)⟩
            obtain ⟨_, hunion_s⟩ :=
              theorem_3_3_proof hα₁ (isTreeIncidence_iff_adj.2 hadj_t₀s.symm)
            have hmem_leaf : (u, e) ∈ leafIncidencesIn T₁ s s(s, t₀) :=
              show IsTreeIncidence T₁ u e ∧ IsLeaf T₁ u ∧ u ∈ treeComponent T₁ s s(s, t₀) from
                ⟨he, hleaf, hreach_del⟩
            have hsub_s : E \ α₁ u e ⊆ E \ α₁ s s(s, t₀) := by
              rw [← hunion_s]
              exact Set.subset_biUnion_of_mem (u := fun p : ι₁ × Sym2 ι₁ ↦ E \ α₁ p.1 p.2)
                hmem_leaf
            rw [hu_compl, hα₁_s] at hsub_s
            obtain ⟨x, hx⟩ := hX_ne
            exact (hsub_s hx).2 hx
          have hs_not_leaf : ¬ IsLeaf T₁ s := by
            intro hs_leaf
            rcases hα₁.isTreeLabelling.leaf_eq_or_union_eq
              (isTreeIncidence_iff_adj.2 hadj_t₀s.symm) hs_leaf with heq | ⟨A, hA_mem, hunion⟩
            · rw [hα₁_s] at heq
              apply hX_compl_not_sub A₀ hA₀
              rw [heq, Set.sdiff_self]
              exact Set.empty_subset A₀
            · rw [hα₁_s] at hunion
              rcases Set.mem_insert_iff.1 hA_mem with rfl | hA𝒜
              · rw [Set.union_self] at hunion
                apply hX_compl_not_sub A₀ hA₀
                rw [hunion, Set.sdiff_self]
                exact Set.empty_subset A₀
              · apply hX_compl_not_sub A hA𝒜
                rintro y ⟨hyE, hyX⟩
                have hy_mem : y ∈ X ∪ A := hunion.symm ▸ hyE
                exact hy_mem.resolve_left hyX
          exact exists_treeLabelling_of_unique_bad_leaf hα₁.isTreeLabelling
            ht₀_leaf hadj_t₀s hs_not_leaf hα₁_s hX_eff.1 ht₀_only_bad
            _ ι₂ T₂ α₂ hα₂ rfl
        · 
          refine ⟨ι₁, inferInstance, T₁, α₁, hα₁.isTreeLabelling.isTernaryTree,
            hα₁.isTreeLabelling.isEfficient, hα₁.isTreeLabelling.compl_eq, ?_,
            hα₁.isTreeLabelling.degree_three_union_eq⟩
          intro u e he hleaf
          by_contra hbad
          exact hex_bad₁ ⟨u, e, he, hleaf, hbad⟩
      · 
        rw [Set.not_nonempty_iff_eq_empty] at hU_ne
        let ℬ : Set (Set β) := {B : Set β | IsEfficient E κ B ∧ ∃ A ∈ 𝒜, B ⊆ A}
        have hℬ_sub : 𝒜 ⊆ ℬ := fun A hA ↦ ⟨h𝒜 A hA, A, hA, subset_rfl⟩
        have hℬ_ax1 : ∀ ⦃X : Set β⦄, IsEfficient E κ X → X ∈ ℬ ∨ E \ X ∈ ℬ := by
          intro X hX
          by_contra! hnot
          have hX_mem : X ∈ uncoveredEfficientSets E κ 𝒜 := by
            refine ⟨hX, fun A hA hXA ↦ hnot.1 ⟨hX, A, hA, hXA⟩,
              fun A hA hEXA ↦ hnot.2 ⟨hX.compl hκ, A, hA, hEXA⟩⟩
          rw [hU_ne] at hX_mem
          exact hX_mem
        have hnot_ax2 : ¬ ∀ ⦃X Y Z : Set β⦄, X ∈ ℬ → Y ∈ ℬ → Z ∈ ℬ → X ∪ Y ∪ Z ≠ E := by
          intro hax2
          exact hno_bias ⟨ℬ, ⟨fun B hB ↦ hB.1, hℬ_ax1, hax2⟩, hℬ_sub⟩
        push Not at hnot_ax2
        obtain ⟨X₁, X₂, X₃, ⟨heff₁, hsub₁⟩, ⟨heff₂, hsub₂⟩, ⟨heff₃, hsub₃⟩, hunion⟩ := hnot_ax2
        exact exists_isTreeLabelling_of_three_sets hκ h𝒜 heff₁ heff₂ heff₃ hsub₁ hsub₂ hsub₃ hunion
  exact hmain _ 𝒜 h𝒜 hno_bias rfl
theorem theorem_3_5_proof {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    (hE : E.Finite) (hκ : IsConnectivityFunction E κ)
    (h𝒜 : ∀ A ∈ 𝒜, IsEfficient E κ A) :
    ((¬ ∃ ℬ, BiasExtends E κ 𝒜 ℬ) ↔
      ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
        IsTreeLabelling E κ 𝒜 T α) ∧
    ((∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
        IsTreeLabelling E κ 𝒜 T α) ↔
      ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
        IsExactTreeLabelling E κ 𝒜 T α) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hno_bias
    obtain ⟨ι, _, T, α, hα⟩ := theorem_3_4_proof hE hκ h𝒜 hno_bias
    exact ⟨ι, inferInstance, T, α, hα.isTreeLabelling⟩
  · rintro ⟨ι, _, T, α, hα⟩ ⟨ℬ, hbias⟩
    exact theorem_3_1_proof hbias hα
  · rintro ⟨ι, _, T, α, hα⟩
    obtain ⟨α', hα'⟩ := theorem_3_2_proof hE hκ hα
    exact ⟨ι, inferInstance, T, α', hα'⟩
  · rintro ⟨ι, _, T, α, hα⟩
    exact ⟨ι, inferInstance, T, α, hα.isTreeLabelling⟩
theorem theorem_3_6_proof [Fintype ι] {E : Set β} {κ : Set β → ℤ} {𝒜 : Set (Set β)}
    (_h𝒜 : ∀ A ∈ 𝒜, IsEfficient E κ A)
    {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (hα : IsExactTreeLabelling E κ 𝒜 T α) :
    E = ∅ ∨ E ∈ 𝒜 ∨
      ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (α' : ι' → Sym2 ι' → Set β),
        IsExactTreeLabelling E κ 𝒜 T' α' ∧
        ∀ v e, IsTreeIncidence T' v e → IsLeaf T' v → α' v e ≠ E := by
  classical
  have hmain : ∀ (n : ℕ) (ι₀ : Type) [Fintype ι₀] (T₀ : SimpleGraph ι₀)
      (α₀ : ι₀ → Sym2 ι₀ → Set β),
      Fintype.card ι₀ = n →
      IsExactTreeLabelling E κ 𝒜 T₀ α₀ →
      E = ∅ ∨ E ∈ 𝒜 ∨
        ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (α' : ι' → Sym2 ι' → Set β),
          IsExactTreeLabelling E κ 𝒜 T' α' ∧
          ∀ v e, IsTreeIncidence T' v e → IsLeaf T' v → α' v e ≠ E := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ι₀ _ T₀ α₀ hcard hα₀
      by_cases hex : ∃ v₀ e₀, IsTreeIncidence T₀ v₀ e₀ ∧ IsLeaf T₀ v₀ ∧ α₀ v₀ e₀ = E
      · obtain ⟨v₀, e₀, he₀, hleaf₀, hα_v₀⟩ := hex
        obtain ⟨v, hadj₀, rfl⟩ := isTreeIncidence_iff_exists_adj.1 he₀
        by_cases hv_leaf : IsLeaf T₀ v
        · have hα_v : α₀ v s(v, v₀) = ∅ := by
            rw [hα₀.isTreeLabelling.compl_eq hadj₀.symm, Sym2.eq_swap, hα_v₀, Set.sdiff_self]
          rcases hα₀.isTreeLabelling.leaf_eq_or_union_eq
            (isTreeIncidence_iff_adj.2 hadj₀.symm) hv_leaf with heq | ⟨A, hA_mem, hunion⟩
          · rw [hα_v] at heq
            exact Or.inl heq.symm
          · rw [hα_v, Set.empty_union] at hunion
            exact Or.inr (Or.inl (hunion ▸ hA_mem))
        · obtain ⟨ι', hfin', T', α', hlt, hexact'⟩ :=
            exists_smaller_exactTreeLabelling_of_leaf_eq hα₀ hleaf₀ hadj₀ hα_v₀ hv_leaf
          rw [hcard] at hlt
          exact @ih _ hlt ι' hfin' T' α' rfl hexact'
      · push Not at hex
        exact Or.inr (Or.inr ⟨ι₀, inferInstance, T₀, α₀, hα₀, hex⟩)
  let eFin := Fintype.equivFin ι
  exact hmain (Fintype.card (Fin (Fintype.card ι))) (Fin (Fintype.card ι))
    (T.map eFin.toEmbedding) (fun v e ↦ α (eFin.symm v) (e.map eFin.symm)) rfl (hα.relabel eFin)
end GraphMinor.GM10
end
section
namespace GraphMinor.GM10
open SimpleGraph Hypergraph
variable {α β ι : Type}
theorem ends_finite (G : Hypergraph α β) (e : β) : (G.ends e).Finite :=
  G.vertexSet_finite.subset fun _ h ↦ G.vertex_mem_of_inc h
theorem edgeSize_le_maxEdgeSize {G : Hypergraph α β} {e : β} (he : e ∈ G.edgeSet) :
    edgeSize G e ≤ maxEdgeSize G :=
  le_csSup ((G.edgeSet_finite.image (edgeSize G)).bddAbove) ⟨e, he, rfl⟩
theorem maxEdgeSize_le_iff {G : Hypergraph α β} {k : ℕ} :
    maxEdgeSize G ≤ k ↔ ∀ e ∈ G.edgeSet, edgeSize G e ≤ k := by
  constructor
  · intro hk e he
    exact (edgeSize_le_maxEdgeSize he).trans hk
  · intro h
    by_cases hE : G.edgeSet.Nonempty
    · refine csSup_le (hE.image _) ?_
      rintro _ ⟨e, he, rfl⟩
      exact h e he
    · rw [Set.not_nonempty_iff_eq_empty] at hE
      simp [maxEdgeSize, hE]
theorem maxEdgeSize_eq_zero_iff {G : Hypergraph α β} :
    maxEdgeSize G = 0 ↔ ∀ e ∈ G.edgeSet, ∀ v, ¬ G.Inc e v := by
  rw [← Nat.le_zero, maxEdgeSize_le_iff]
  refine forall₂_congr fun e _ ↦ ?_
  rw [Nat.le_zero, edgeSize, Set.ncard_eq_zero (ends_finite G e), Set.eq_empty_iff_forall_notMem]
  rfl
theorem nonempty_of_one_le_maxEdgeSize {G : Hypergraph α β} (hγ : 1 ≤ maxEdgeSize G) :
    G.edgeSet.Nonempty ∧ G.vertexSet.Nonempty := by
  have hnot0 : ¬ maxEdgeSize G = 0 := by omega
  rw [maxEdgeSize_eq_zero_iff] at hnot0
  push Not at hnot0
  obtain ⟨e, he, v, hinc⟩ := hnot0
  exact ⟨⟨e, he⟩, ⟨v, G.vertex_mem_of_inc hinc⟩⟩
theorem maxEdgeSize_le_tangleNumber (G : Hypergraph α β) :
    maxEdgeSize G ≤ tangleNumber G := by
  rw [maxEdgeSize_le_iff]
  intro e he
  by_cases hsize : 1 ≤ edgeSize G e
  · exact (theorem_2_4_proof hsize he le_rfl).le_tangleNumber
  · omega
theorem IsBranchDecomposition.two_le_ncard_edgeSet [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β} (h : IsBranchDecomposition G T τ) :
    2 ≤ G.edgeSet.ncard := by
  have himg : τ '' leafSet T = G.edgeSet := h.bijOn.image_eq
  rw [← himg, h.bijOn.injOn.ncard_image]
  exact h.isTernaryTree.two_le_ncard_leafSet
theorem branchWidth_eq_zero_of_ncard_edgeSet_le_one {G : Hypergraph α β}
    (h : G.edgeSet.ncard ≤ 1) : branchWidth G = 0 := by
  suffices {w : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → β),
      IsBranchDecomposition G T τ ∧ branchDecompWidth G T τ = w} = ∅ by
    simp [branchWidth, this]
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ι, _, T, τ, hbd, _⟩
  have h2 := hbd.two_le_ncard_edgeSet
  omega
theorem branchEdgeOrder_le_branchDecompWidth [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β} {e : Sym2 ι} (he : e ∈ T.edgeSet) :
    branchEdgeOrder G T τ e ≤ branchDecompWidth G T τ :=
  le_csSup (((Set.toFinite T.edgeSet).image (branchEdgeOrder G T τ)).bddAbove) ⟨e, he, rfl⟩
theorem branchDecompWidth_le_iff [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β} {k : ℕ} :
    branchDecompWidth G T τ ≤ k ↔ ∀ e ∈ T.edgeSet, branchEdgeOrder G T τ e ≤ k := by
  constructor
  · intro hk e he
    exact (branchEdgeOrder_le_branchDecompWidth he).trans hk
  · intro h
    by_cases hE : T.edgeSet.Nonempty
    · refine csSup_le (hE.image _) ?_
      rintro _ ⟨e, he, rfl⟩
      exact h e he
    · rw [Set.not_nonempty_iff_eq_empty] at hE
      simp [branchDecompWidth, hE]
theorem branchWidth_eq_zero_of_maxEdgeSize_eq_zero {G : Hypergraph α β}
    (hγ : maxEdgeSize G = 0) : branchWidth G = 0 := by
  have hno_inc := maxEdgeSize_eq_zero_iff.1 hγ
  have hwidth_zero : ∀ (ι : Type) [Fintype ι] (T : SimpleGraph ι) (τ : ι → β),
      IsBranchDecomposition G T τ → branchDecompWidth G T τ = 0 := by
    intro ι _ T τ hbd
    rw [← Nat.le_zero, branchDecompWidth_le_iff]
    intro e _
    rw [Nat.le_zero, branchEdgeOrder, Set.ncard_eq_zero (G.vertexSet_finite.subset fun _ h ↦ h.1),
      Set.eq_empty_iff_forall_notMem]
    rintro v ⟨_, t₁, ht₁, _, _, _, hinc₁, _⟩
    exact hno_inc (τ t₁) (hbd.bijOn.mapsTo ht₁) v hinc₁
  by_cases hS : {w : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → β),
      IsBranchDecomposition G T τ ∧ branchDecompWidth G T τ = w}.Nonempty
  · obtain ⟨w, ι, _, T, τ, hbd, rfl⟩ := hS
    have hw0 : branchDecompWidth G T τ = 0 := hwidth_zero ι T τ hbd
    exact Nat.eq_zero_of_le_zero (hw0 ▸ Nat.sInf_le ⟨ι, inferInstance, T, τ, hbd, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    simp [branchWidth, hS]
theorem tangleNumber_le_one_of_maxEdgeSize_eq_zero {G : Hypergraph α β}
    (hγ : maxEdgeSize G = 0) : tangleNumber G ≤ 1 := by
  have hno_inc := maxEdgeSize_eq_zero_iff.1 hγ
  by_contra! hgt
  have h2 : 2 ≤ tangleNumber G := hgt
  obtain ⟨𝒯, h𝒯⟩ := exists_isTangle_of_le_tangleNumber (by omega) h2
  have hsep_bot : G.IsSeparation ⊥ G := by
    rw [isSeparation_iff_of_le bot_le le_rfl]
    simp
  have hord_bot : separationOrder (⊥ : Hypergraph α β) G < 2 := by
    simp [separationOrder]
  have hbot_mem : (⊥, G) ∈ 𝒯 :=
    (h𝒯.axiom1 hsep_bot hord_bot).resolve_right fun hG ↦ h𝒯.axiom3 hG rfl
  obtain ⟨A, B, hext, _, _⟩ := h𝒯.exists_isExtreme hbot_mem
  have hAB := hext.1
  have hB_empty : B.edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro heB
    have heG : e ∈ G.edgeSet := (h𝒯.isSeparation hAB).right_le.edgeSet_subset heB
    have hends : B.ends e ⊆ A.vertexSet := by
      rintro v hv
      have hincG : G.Inc e v := inc_of_le (h𝒯.isSeparation hAB).right_le hv
      exact (hno_inc e heG v hincG).elim
    exact theorem_2_8_no_edge_ends_subset h𝒯 hext heB hends
  have hA_eq : A.edgeSet = G.edgeSet := by
    have hunion := (h𝒯.isSeparation hAB).edgeSet_union
    rwa [hB_empty, Set.union_empty] at hunion
  have h3 : (A ∪ A ∪ A).edgeSet = G.edgeSet := by
    simp [union_edgeSet, hA_eq]
  exact theorem_2_3_proof h𝒯 (by omega) hAB hAB hAB h3
theorem tangleNumber_eq_one_of_maxEdgeSize_eq_zero {G : Hypergraph α β}
    (hγ : maxEdgeSize G = 0) (hV : G.vertexSet.Nonempty) :
    tangleNumber G = 1 := by
  have hle := tangleNumber_le_one_of_maxEdgeSize_eq_zero hγ
  obtain ⟨θ, 𝒯, h𝒯⟩ := (theorem_2_5_proof G).2 hV
  have hge : 1 ≤ tangleNumber G := h𝒯.one_le.trans h𝒯.le_tangleNumber
  omega
theorem tangleNumber_eq_zero_iff {G : Hypergraph α β} :
    tangleNumber G = 0 ↔ G.vertexSet = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← theorem_2_5_proof]
  constructor
  · rintro h0 ⟨θ, 𝒯, h𝒯⟩
    have h1 := h𝒯.one_le
    have h2 := h𝒯.le_tangleNumber
    omega
  · intro hne
    by_contra! hpos
    obtain ⟨𝒯, h𝒯⟩ := exists_isTangle_of_le_tangleNumber le_rfl (Nat.one_le_iff_ne_zero.2 hpos)
    exact hne ⟨1, 𝒯, h𝒯⟩
def branchEdgeBoundary (G : Hypergraph α β) (X : Set β) : Set α :=
  {v ∈ G.vertexSet | (∃ e ∈ X, G.Inc e v) ∧ (∃ e ∈ G.edgeSet \ X, G.Inc e v)}
noncomputable def kappa0 (G : Hypergraph α β) (X : Set β) : ℤ :=
  ((branchEdgeBoundary G X).ncard : ℤ)
noncomputable def edgeConnFunc (G : Hypergraph α β) (k : ℕ) (X : Set β) : ℤ :=
  kappa0 G X - (k : ℤ)
def singletonEdges (G : Hypergraph α β) : Set (Set β) :=
  (fun e : β ↦ ({e} : Set β)) '' G.edgeSet
theorem branchEdgeBoundary_finite (G : Hypergraph α β) (X : Set β) :
    (branchEdgeBoundary G X).Finite :=
  G.vertexSet_finite.subset fun _ h ↦ h.1
theorem branchEdgeBoundary_compl {G : Hypergraph α β} {X : Set β} (hX : X ⊆ G.edgeSet) :
    branchEdgeBoundary G (G.edgeSet \ X) = branchEdgeBoundary G X := by
  ext v
  simp only [branchEdgeBoundary, Set.mem_sep_iff, Set.sdiff_sdiff_right_self, Set.inter_eq_right.2 hX]
  exact and_congr_right fun _ ↦ and_comm
theorem isConnectivityFunction_edgeConnFunc (G : Hypergraph α β) (k : ℕ) :
    IsConnectivityFunction G.edgeSet (edgeConnFunc G k) where
  compl_eq {X} hX := by
    simp only [edgeConnFunc, kappa0, branchEdgeBoundary_compl hX]
  submodular {X Y} _ _ := by
    have hsub_union :
        branchEdgeBoundary G (X ∪ Y) ⊆ branchEdgeBoundary G X ∪ branchEdgeBoundary G Y := by
      rintro v ⟨hv, ⟨e₁, he₁, hinc₁⟩, ⟨e₂, ⟨he₂G, he₂XY⟩, hinc₂⟩⟩
      rcases he₁ with he₁X | he₁Y
      · exact Or.inl ⟨hv, ⟨e₁, he₁X, hinc₁⟩, ⟨e₂, ⟨he₂G, fun h ↦ he₂XY (Or.inl h)⟩, hinc₂⟩⟩
      · exact Or.inr ⟨hv, ⟨e₁, he₁Y, hinc₁⟩, ⟨e₂, ⟨he₂G, fun h ↦ he₂XY (Or.inr h)⟩, hinc₂⟩⟩
    have hsub_inter :
        branchEdgeBoundary G (X ∩ Y) ⊆ branchEdgeBoundary G X ∪ branchEdgeBoundary G Y := by
      rintro v ⟨hv, ⟨e₁, ⟨he₁X, he₁Y⟩, hinc₁⟩, ⟨e₂, ⟨he₂G, he₂XY⟩, hinc₂⟩⟩
      by_cases he₂X : e₂ ∈ X
      · have he₂Y : e₂ ∉ Y := fun h ↦ he₂XY ⟨he₂X, h⟩
        exact Or.inr ⟨hv, ⟨e₁, he₁Y, hinc₁⟩, ⟨e₂, ⟨he₂G, he₂Y⟩, hinc₂⟩⟩
      · exact Or.inl ⟨hv, ⟨e₁, he₁X, hinc₁⟩, ⟨e₂, ⟨he₂G, he₂X⟩, hinc₂⟩⟩
    have hsub_both : branchEdgeBoundary G (X ∪ Y) ∩ branchEdgeBoundary G (X ∩ Y) ⊆
        branchEdgeBoundary G X ∩ branchEdgeBoundary G Y := by
      rintro v ⟨⟨hv, _, ⟨e₂, ⟨he₂G, he₂XY⟩, hinc₂⟩⟩, ⟨_, ⟨e₁, ⟨he₁X, he₁Y⟩, hinc₁⟩, _⟩⟩
      refine ⟨⟨hv, ⟨e₁, he₁X, hinc₁⟩, ⟨e₂, ⟨he₂G, fun h ↦ he₂XY (Or.inl h)⟩, hinc₂⟩⟩,
        ⟨hv, ⟨e₁, he₁Y, hinc₁⟩, ⟨e₂, ⟨he₂G, fun h ↦ he₂XY (Or.inr h)⟩, hinc₂⟩⟩⟩
    have h1 : (branchEdgeBoundary G (X ∪ Y) ∪ branchEdgeBoundary G (X ∩ Y)).ncard ≤
        (branchEdgeBoundary G X ∪ branchEdgeBoundary G Y).ncard :=
      Set.ncard_le_ncard (Set.union_subset hsub_union hsub_inter)
        ((branchEdgeBoundary_finite G X).union (branchEdgeBoundary_finite G Y))
    have h2 : (branchEdgeBoundary G (X ∪ Y) ∩ branchEdgeBoundary G (X ∩ Y)).ncard ≤
        (branchEdgeBoundary G X ∩ branchEdgeBoundary G Y).ncard :=
      Set.ncard_le_ncard hsub_both ((branchEdgeBoundary_finite G X).inter_of_left _)
    have heq1 :=
      Set.ncard_union_add_ncard_inter (branchEdgeBoundary G (X ∪ Y)) (branchEdgeBoundary G (X ∩ Y))
        (branchEdgeBoundary_finite G (X ∪ Y)) (branchEdgeBoundary_finite G (X ∩ Y))
    have heq2 := Set.ncard_union_add_ncard_inter (branchEdgeBoundary G X) (branchEdgeBoundary G Y)
      (branchEdgeBoundary_finite G X) (branchEdgeBoundary_finite G Y)
    dsimp [edgeConnFunc, kappa0]
    omega
theorem singletonEdges_isEfficient {G : Hypergraph α β} {k : ℕ} (hk : maxEdgeSize G ≤ k) :
    ∀ A ∈ singletonEdges G, IsEfficient G.edgeSet (edgeConnFunc G k) A := by
  rintro _ ⟨e, he, rfl⟩
  refine ⟨Set.singleton_subset_iff.2 he, ?_⟩
  have hsub : branchEdgeBoundary G {e} ⊆ G.ends e := by
    rintro v ⟨_, ⟨e', he', hinc⟩, _⟩
    rw [Set.mem_singleton_iff] at he'
    exact he' ▸ hinc
  have hle : (branchEdgeBoundary G {e}).ncard ≤ edgeSize G e :=
    Set.ncard_le_ncard hsub (ends_finite G e)
  have hle_k : edgeSize G e ≤ k := (edgeSize_le_maxEdgeSize he).trans hk
  dsimp [edgeConnFunc, kappa0]
  omega
def sepLeft (G : Hypergraph α β) (X : Set β) : Hypergraph α β where
  vertexSet := {v ∈ G.vertexSet | (∃ e ∈ X ∩ G.edgeSet, G.Inc e v) ∨ ∀ e ∈ G.edgeSet, ¬ G.Inc e v}
  edgeSet := X ∩ G.edgeSet
  Inc e v := e ∈ X ∧ G.Inc e v
  vertex_mem_of_inc e _ h :=
    ⟨G.vertex_mem_of_inc h.2, Or.inl ⟨e, ⟨h.1, G.edge_mem_of_inc h.2⟩, h.2⟩⟩
  edge_mem_of_inc _ _ h := ⟨h.1, G.edge_mem_of_inc h.2⟩
  vertexSet_finite := G.vertexSet_finite.subset fun _ h ↦ h.1
  edgeSet_finite := G.edgeSet_finite.subset Set.inter_subset_right
def sepRight (G : Hypergraph α β) (X : Set β) : Hypergraph α β where
  vertexSet := {v ∈ G.vertexSet | ∃ e ∈ G.edgeSet \ X, G.Inc e v}
  edgeSet := G.edgeSet \ X
  Inc e v := e ∈ G.edgeSet \ X ∧ G.Inc e v
  vertex_mem_of_inc e _ h := ⟨G.vertex_mem_of_inc h.2, e, h.1, h.2⟩
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := G.vertexSet_finite.subset fun _ h ↦ h.1
  edgeSet_finite := G.edgeSet_finite.subset Set.sdiff_subset
theorem sepLeft_le (G : Hypergraph α β) (X : Set β) : sepLeft G X ≤ G where
  vertexSet_subset _ h := h.1
  edgeSet_subset := Set.inter_subset_right
  ends_eq e he := by
    ext v
    simp [ends, sepLeft, he.1]
theorem sepRight_le (G : Hypergraph α β) (X : Set β) : sepRight G X ≤ G where
  vertexSet_subset _ h := h.1
  edgeSet_subset := Set.sdiff_subset
  ends_eq e he := by
    ext v
    simp [ends, sepRight, he.1, he.2]
theorem isSeparation_sepLeft_sepRight (G : Hypergraph α β) (X : Set β) :
    G.IsSeparation (sepLeft G X) (sepRight G X) := by
  rw [isSeparation_iff_of_le (sepLeft_le G X) (sepRight_le G X)]
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [sepLeft, sepRight, Set.mem_union, Set.mem_sep_iff]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      by_cases hex : ∃ e ∈ G.edgeSet, G.Inc e v
      · obtain ⟨e, heG, hinc⟩ := hex
        by_cases heX : e ∈ X
        · exact Or.inl ⟨hv, Or.inl ⟨e, ⟨heX, heG⟩, hinc⟩⟩
        · exact Or.inr ⟨hv, e, ⟨heG, heX⟩, hinc⟩
      · push Not at hex
        exact Or.inl ⟨hv, Or.inr hex⟩
  · ext e
    simp only [sepLeft, sepRight, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  · ext e
    change e ∈ (X ∩ G.edgeSet) ∩ (G.edgeSet \ X) ↔ e ∈ (∅ : Set β)
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    tauto
theorem separationOrder_sepLeft_sepRight (G : Hypergraph α β) {X : Set β}
    (hX : X ⊆ G.edgeSet) :
    separationOrder (sepLeft G X) (sepRight G X) = (branchEdgeBoundary G X).ncard := by
  rw [separationOrder]
  congr 1
  ext v
  change v ∈ (sepLeft G X).vertexSet ∧ v ∈ (sepRight G X).vertexSet ↔ v ∈ branchEdgeBoundary G X
  simp only [sepLeft, sepRight, branchEdgeBoundary, Set.mem_sep_iff,
    Set.inter_eq_self_of_subset_left hX]
  constructor
  · rintro ⟨⟨hv, h1 | hiso⟩, ⟨_, e₂, he₂, hinc₂⟩⟩
    · exact ⟨hv, h1, e₂, he₂, hinc₂⟩
    · exact (hiso e₂ he₂.1 hinc₂).elim
  · rintro ⟨hv, h1, h2⟩
    exact ⟨⟨hv, Or.inl h1⟩, ⟨hv, h2⟩⟩
theorem branchEdgeBoundary_subset_of_isSeparation {G A B : Hypergraph α β}
    (hsep : G.IsSeparation A B) :
    branchEdgeBoundary G A.edgeSet ⊆ (A ∩ B).vertexSet := by
  rintro v ⟨_, ⟨e₁, he₁A, hinc₁⟩, ⟨e₂, ⟨he₂G, he₂notA⟩, hinc₂⟩⟩
  have he₂B : e₂ ∈ B.edgeSet :=
    (hsep.edgeSet_union.symm ▸ he₂G).resolve_left he₂notA
  have hvA : v ∈ A.vertexSet :=
    A.vertex_mem_of_inc ((inc_iff_of_le hsep.left_le he₁A).2 hinc₁)
  have hvB : v ∈ B.vertexSet :=
    B.vertex_mem_of_inc ((inc_iff_of_le hsep.right_le he₂B).2 hinc₂)
  exact ⟨hvA, hvB⟩
theorem isEfficient_edgeSet_of_isSeparation {G A B : Hypergraph α β} {k : ℕ}
    (hsep : G.IsSeparation A B) (hord : separationOrder A B < k + 1) :
    IsEfficient G.edgeSet (edgeConnFunc G k) A.edgeSet := by
  refine ⟨hsep.left_le.edgeSet_subset, ?_⟩
  have hle : (branchEdgeBoundary G A.edgeSet).ncard ≤ separationOrder A B :=
    Set.ncard_le_ncard (branchEdgeBoundary_subset_of_isSeparation hsep) (A ∩ B).vertexSet_finite
  dsimp [edgeConnFunc, kappa0]
  omega
theorem theorem_4_3_claim_1 {G : Hypergraph α β} {k : ℕ}
    (hγ : 1 ≤ maxEdgeSize G) (hk : maxEdgeSize G ≤ k) :
    (∃ ℬ, BiasExtends G.edgeSet (edgeConnFunc G k) (singletonEdges G) ℬ) ↔
      ∃ 𝒯, IsTangle G (k + 1) 𝒯 := by
  constructor
  · rintro ⟨ℬ, hbias, hsub⟩
    let 𝒯 : Set (Hypergraph α β × Hypergraph α β) :=
      {p | G.IsSeparation p.1 p.2 ∧ separationOrder p.1 p.2 < k + 1 ∧ p.1.edgeSet ∈ ℬ}
    refine ⟨𝒯, (theorem_2_7_proof (by omega) (fun _ _ h ↦ h.1) (fun _ _ h ↦ h.2.1) ?_ ?_).2 ?_⟩
    · intro A B hsep hord
      have heffA : IsEfficient G.edgeSet (edgeConnFunc G k) A.edgeSet :=
        isEfficient_edgeSet_of_isSeparation hsep hord
      rcases hbias.mem_or_compl_mem heffA with hA | hcompl
      · exact Or.inl ⟨hsep, hord, hA⟩
      · have hB_eq : B.edgeSet = G.edgeSet \ A.edgeSet := by
          ext e
          simp only [Set.mem_sdiff]
          exact ⟨fun heB ↦ ⟨hsep.right_le.edgeSet_subset heB, hsep.notMem_edgeSet_left heB⟩,
            fun ⟨heG, henotA⟩ ↦ (hsep.edgeSet_union.symm ▸ heG).resolve_left henotA⟩
        rw [← hB_eq] at hcompl
        exact Or.inr ⟨hsep.symm, by rwa [separationOrder_comm], hcompl⟩
    · intro A₁ B₁ A₂ B₂ A₃ B₃ h1 h2 h3 hU
      have hE : A₁.edgeSet ∪ A₂.edgeSet ∪ A₃.edgeSet = G.edgeSet :=
        congrArg Hypergraph.edgeSet hU
      exact hbias.union_ne h1.2.2 h2.2.2 h3.2.2 hE
    · intro e he hsize
      refine ⟨isSeparation_edgeHypergraph_deleteEdges he, ?_, ?_⟩
      · rwa [separationOrder_edgeHypergraph_deleteEdges]
      · exact hsub ⟨e, he, rfl⟩
  · rintro ⟨𝒯, h𝒯⟩
    let ℬ : Set (Set β) := {X | ∃ A B, (A, B) ∈ 𝒯 ∧ A.edgeSet = X}
    refine ⟨ℬ, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro X ⟨A, B, hAB, rfl⟩
      exact isEfficient_edgeSet_of_isSeparation (h𝒯.isSeparation hAB) (h𝒯.order_lt hAB)
    · intro X hX
      have hsep := isSeparation_sepLeft_sepRight G X
      have hord : separationOrder (sepLeft G X) (sepRight G X) < k + 1 := by
        rw [separationOrder_sepLeft_sepRight G hX.1]
        have hle := hX.2
        dsimp [edgeConnFunc, kappa0] at hle
        omega
      rcases h𝒯.axiom1 hsep hord with h1 | h2
      · left
        exact ⟨sepLeft G X, sepRight G X, h1, Set.inter_eq_self_of_subset_left hX.1⟩
      · right
        exact ⟨sepRight G X, sepLeft G X, h2, rfl⟩
    · rintro X₁ X₂ X₃ ⟨A₁, B₁, h1, rfl⟩ ⟨A₂, B₂, h2, rfl⟩ ⟨A₃, B₃, h3, rfl⟩
      exact theorem_2_3_proof h𝒯 (by omega) h1 h2 h3
    · rintro _ ⟨e, he, rfl⟩
      have hsize : edgeSize G e < k + 1 := by
        have := (edgeSize_le_maxEdgeSize he).trans hk
        omega
      have hmem := (theorem_2_7_proof (by omega) (fun _ _ h ↦ h𝒯.isSeparation h)
        (fun _ _ h ↦ h𝒯.order_lt h) h𝒯.axiom1 h𝒯.axiom2).1 h𝒯 e he hsize
      exact ⟨edgeHypergraph G e, G.deleteEdges {e}, hmem, rfl⟩
theorem exists_branchDecomposition_of_exactTreeLabelling_of_isEfficient [Fintype ι]
    {G : Hypergraph α β} {k : ℕ}
    (h𝒜 : ∀ A ∈ singletonEdges G, IsEfficient G.edgeSet (edgeConnFunc G k) A)
    (hcard : 2 ≤ G.edgeSet.ncard) {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (hα : IsExactTreeLabelling G.edgeSet (edgeConnFunc G k) (singletonEdges G) T α) :
    ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ : ι' → β),
      IsBranchDecomposition G T' τ ∧ branchDecompWidth G T' τ ≤ k := by
  classical
  have hE_ne_empty : G.edgeSet ≠ ∅ := by
    intro h
    have : G.edgeSet.ncard = 0 := by simp [h]
    omega
  have hE_not_mem : G.edgeSet ∉ singletonEdges G := by
    rintro ⟨e, _, heq⟩
    have : G.edgeSet.ncard = 1 := by rw [← heq, Set.ncard_singleton]
    omega
  rcases theorem_3_6_proof h𝒜 hα with h1 | h2 | ⟨ι', _, T', α', hα', hneE⟩
  · exact (hE_ne_empty h1).elim
  · exact (hE_not_mem h2).elim
  · have hT' := hα'.isTreeLabelling.isTernaryTree
    have hleaf_singleton : ∀ v ∈ leafSet T', ∃ f ∈ G.edgeSet,
        ∀ e, IsTreeIncidence T' v e → G.edgeSet \ α' v e = {f} := by
      intro v hv
      obtain ⟨w, hadj, hw_uniq⟩ := hT'.exists_adj_of_isLeaf hv
      have hinc : IsTreeIncidence T' v s(v, w) := isTreeIncidence_iff_adj.2 hadj
      rcases hα'.isTreeLabelling.leaf_eq_or_union_eq hinc hv with heq | ⟨A, ⟨f, hf, rfl⟩, hunion⟩
      · exact (hneE v s(v, w) hinc hv heq).elim
      · refine ⟨f, hf, fun e he ↦ ?_⟩
        obtain ⟨w', hadj', rfl⟩ := isTreeIncidence_iff_exists_adj.1 he
        have hw' : w' = w := hw_uniq w' hadj'
        rw [hw']
        have hnot_mem : f ∉ α' v s(v, w) := by
          intro hf_in
          apply hneE v s(v, w) hinc hv
          rw [← hunion, Set.union_eq_left.2 (Set.singleton_subset_iff.2 hf_in)]
        ext x
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hxE, hx_not⟩
          have hx_u : x ∈ α' v s(v, w) ∪ {f} := hunion.symm ▸ hxE
          exact Set.mem_singleton_iff.1 (hx_u.resolve_left hx_not)
        · rintro rfl
          exact ⟨hf, hnot_mem⟩
    obtain ⟨e_def, _⟩ : G.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.2 hE_ne_empty
    let τ (v : ι') : β :=
      if hv : v ∈ leafSet T' then (hleaf_singleton v hv).choose else e_def
    have hτ_mem : ∀ v ∈ leafSet T', τ v ∈ G.edgeSet := by
      intro v hv
      simp only [τ, hv, ↓reduceDIte]
      exact (hleaf_singleton v hv).choose_spec.1
    have hτ_compl : ∀ v ∈ leafSet T', ∀ e, IsTreeIncidence T' v e →
        G.edgeSet \ α' v e = {τ v} := by
      intro v hv e he
      simp only [τ, hv, ↓reduceDIte]
      exact (hleaf_singleton v hv).choose_spec.2 e he
    have hcomp_img : ∀ u w : ι', T'.Adj u w →
        G.edgeSet \ α' u s(u, w) = τ '' (leafSet T' ∩ treeComponent T' u s(u, w)) := by
      intro u w hadj
      obtain ⟨_, hunion⟩ := theorem_3_3_proof hα' (isTreeIncidence_iff_adj.2 hadj)
      rw [← hunion]
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff, exists_prop, Prod.exists]
      constructor
      · rintro ⟨v, e, ⟨hve, hv_leaf, hv_comp⟩, hx⟩
        rw [hτ_compl v hv_leaf e hve, Set.mem_singleton_iff] at hx
        exact ⟨v, ⟨hv_leaf, hv_comp⟩, hx.symm⟩
      · rintro ⟨v, ⟨hv_leaf, hv_comp⟩, rfl⟩
        obtain ⟨z, hadj_z, _⟩ := hT'.exists_adj_of_isLeaf hv_leaf
        have hve : IsTreeIncidence T' v s(v, z) := isTreeIncidence_iff_adj.2 hadj_z
        refine ⟨v, s(v, z), ⟨hve, hv_leaf, hv_comp⟩, ?_⟩
        rw [hτ_compl v hv_leaf s(v, z) hve]
        exact Set.mem_singleton (τ v)
    have hcomp_label : ∀ u w : ι', T'.Adj u w →
        α' u s(u, w) = τ '' (leafSet T' ∩ treeComponent T' w s(w, u)) := by
      intro u w hadj
      have h1 : G.edgeSet \ α' w s(w, u) = α' u s(u, w) := by
        rw [Sym2.eq_swap, ← hα'.isTreeLabelling.compl_eq hadj]
      rw [← h1, hcomp_img w u hadj.symm]
    obtain ⟨u₀⟩ := hT'.isTree.connected.nonempty
    have hex_adj₀ : ∃ w₀, T'.Adj u₀ w₀ := by
      by_cases hleaf₀ : IsLeaf T' u₀
      · obtain ⟨w₀, hw₀, _⟩ := hT'.exists_adj_of_isLeaf hleaf₀
        exact ⟨w₀, hw₀⟩
      · obtain ⟨w₀, _, _, _, _, _, hiff⟩ := hT'.exists_three_adj_of_not_isLeaf hleaf₀
        exact ⟨w₀, (hiff w₀).2 (Or.inl rfl)⟩
    obtain ⟨w₀, hadj₀⟩ := hex_adj₀
    have hbij : Set.BijOn τ (leafSet T') G.edgeSet := by
      refine ⟨hτ_mem, ?_, ?_⟩
      · intro v₁ hv₁ v₂ hv₂ hτ_eq
        obtain ⟨z₁, hadj₁, _⟩ := hT'.exists_adj_of_isLeaf hv₁
        obtain ⟨z₂, hadj₂, _⟩ := hT'.exists_adj_of_isLeaf hv₂
        have hinc₁ : IsTreeIncidence T' v₁ s(v₁, z₁) := isTreeIncidence_iff_adj.2 hadj₁
        have hinc₂ : IsTreeIncidence T' v₂ s(v₂, z₂) := isTreeIncidence_iff_adj.2 hadj₂
        have hnot_disj : ¬ Disjoint (G.edgeSet \ α' v₁ s(v₁, z₁)) (G.edgeSet \ α' v₂ s(v₂, z₂)) := by
          rw [hτ_compl v₁ hv₁ _ hinc₁, hτ_compl v₂ hv₂ _ hinc₂, hτ_eq, Set.disjoint_singleton]
          exact not_ne_iff.2 rfl
        by_cases hv₁_c : v₁ ∈ treeComponent T' u₀ s(u₀, w₀)
        · by_cases hv₂_c : v₂ ∈ treeComponent T' u₀ s(u₀, w₀)
          · obtain ⟨hdisj, _⟩ := theorem_3_3_proof hα' (isTreeIncidence_iff_adj.2 hadj₀)
            have hm₁ : (v₁, s(v₁, z₁)) ∈ leafIncidencesIn T' u₀ s(u₀, w₀) := ⟨hinc₁, hv₁, hv₁_c⟩
            have hm₂ : (v₂, s(v₂, z₂)) ∈ leafIncidencesIn T' u₀ s(u₀, w₀) := ⟨hinc₂, hv₂, hv₂_c⟩
            by_contra hne
            exact hnot_disj (hdisj hm₁ hm₂ (fun h ↦ hne (Prod.mk.inj h).1))
          · have hv₂_w : v₂ ∈ treeComponent T' w₀ s(w₀, u₀) :=
              (notMem_treeComponent_iff hT'.isTree hadj₀).1 hv₂_c
            have h1 : τ v₁ ∈ G.edgeSet \ α' u₀ s(u₀, w₀) := by
              rw [hcomp_img u₀ w₀ hadj₀]
              exact ⟨v₁, ⟨hv₁, hv₁_c⟩, rfl⟩
            have h2 : τ v₁ ∈ α' u₀ s(u₀, w₀) := by
              rw [hτ_eq, hcomp_label u₀ w₀ hadj₀]
              exact ⟨v₂, ⟨hv₂, hv₂_w⟩, rfl⟩
            exact (h1.2 h2).elim
        · have hv₁_w : v₁ ∈ treeComponent T' w₀ s(w₀, u₀) :=
            (notMem_treeComponent_iff hT'.isTree hadj₀).1 hv₁_c
          by_cases hv₂_c : v₂ ∈ treeComponent T' u₀ s(u₀, w₀)
          · have h1 : τ v₂ ∈ G.edgeSet \ α' u₀ s(u₀, w₀) := by
              rw [hcomp_img u₀ w₀ hadj₀]
              exact ⟨v₂, ⟨hv₂, hv₂_c⟩, rfl⟩
            have h2 : τ v₂ ∈ α' u₀ s(u₀, w₀) := by
              rw [← hτ_eq, hcomp_label u₀ w₀ hadj₀]
              exact ⟨v₁, ⟨hv₁, hv₁_w⟩, rfl⟩
            exact (h1.2 h2).elim
          · have hv₂_w : v₂ ∈ treeComponent T' w₀ s(w₀, u₀) :=
              (notMem_treeComponent_iff hT'.isTree hadj₀).1 hv₂_c
            obtain ⟨hdisj, _⟩ := theorem_3_3_proof hα' (isTreeIncidence_iff_adj.2 hadj₀.symm)
            have hm₁ : (v₁, s(v₁, z₁)) ∈ leafIncidencesIn T' w₀ s(w₀, u₀) := ⟨hinc₁, hv₁, hv₁_w⟩
            have hm₂ : (v₂, s(v₂, z₂)) ∈ leafIncidencesIn T' w₀ s(w₀, u₀) := ⟨hinc₂, hv₂, hv₂_w⟩
            by_contra hne
            exact hnot_disj (hdisj hm₁ hm₂ (fun h ↦ hne (Prod.mk.inj h).1))
      · intro x hx
        by_cases hx_in : x ∈ α' u₀ s(u₀, w₀)
        · rw [hcomp_label u₀ w₀ hadj₀] at hx_in
          obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hx_in
          exact ⟨v, hv, rfl⟩
        · have hx_compl : x ∈ G.edgeSet \ α' u₀ s(u₀, w₀) := ⟨hx, hx_in⟩
          rw [hcomp_img u₀ w₀ hadj₀] at hx_compl
          obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hx_compl
          exact ⟨v, hv, rfl⟩
    refine ⟨ι', inferInstance, T', τ, ⟨hT', hbij⟩, ?_⟩
    rw [branchDecompWidth_le_iff]
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : T'.Adj u w := T'.mem_edgeSet.1 he
      have hsub : {v ∈ G.vertexSet | ∃ t₁ ∈ leafSet T', ∃ t₂ ∈ leafSet T',
          ¬ (T'.deleteEdges {s(u, w)}).Reachable t₁ t₂ ∧ G.Inc (τ t₁) v ∧ G.Inc (τ t₂) v} ⊆
          branchEdgeBoundary G (α' u s(u, w)) := by
        rintro v ⟨hv, t₁, ht₁, t₂, ht₂, hnot_reach, hinc₁, hinc₂⟩
        rw [not_reachable_deleteEdges_iff_treeComponent hT'.isTree hadj] at hnot_reach
        rcases hnot_reach with ⟨ht₁_c, ht₂_w⟩ | ⟨ht₁_w, ht₂_c⟩
        · have hτ₂ : τ t₂ ∈ α' u s(u, w) := by
            rw [hcomp_label u w hadj]
            exact ⟨t₂, ⟨ht₂, ht₂_w⟩, rfl⟩
          have hτ₁ : τ t₁ ∈ G.edgeSet \ α' u s(u, w) := by
            rw [hcomp_img u w hadj]
            exact ⟨t₁, ⟨ht₁, ht₁_c⟩, rfl⟩
          exact ⟨hv, ⟨τ t₂, hτ₂, hinc₂⟩, ⟨τ t₁, hτ₁, hinc₁⟩⟩
        · have hτ₁ : τ t₁ ∈ α' u s(u, w) := by
            rw [hcomp_label u w hadj]
            exact ⟨t₁, ⟨ht₁, ht₁_w⟩, rfl⟩
          have hτ₂ : τ t₂ ∈ G.edgeSet \ α' u s(u, w) := by
            rw [hcomp_img u w hadj]
            exact ⟨t₂, ⟨ht₂, ht₂_c⟩, rfl⟩
          exact ⟨hv, ⟨τ t₁, hτ₁, hinc₁⟩, ⟨τ t₂, hτ₂, hinc₂⟩⟩
      have hle_bd : branchEdgeOrder G T' τ s(u, w) ≤ (branchEdgeBoundary G (α' u s(u, w))).ncard :=
        Set.ncard_le_ncard hsub (branchEdgeBoundary_finite G _)
      have heff := (hα'.isTreeLabelling.isEfficient (isTreeIncidence_iff_adj.2 hadj)).2
      dsimp [edgeConnFunc, kappa0] at heff
      omega
theorem exists_branchDecomposition_of_exactTreeLabelling [Fintype ι]
    {G : Hypergraph α β} {k : ℕ} (hk : maxEdgeSize G ≤ k)
    (hcard : 2 ≤ G.edgeSet.ncard) {T : SimpleGraph ι} {α : ι → Sym2 ι → Set β}
    (hα : IsExactTreeLabelling G.edgeSet (edgeConnFunc G k) (singletonEdges G) T α) :
    ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ : ι' → β),
      IsBranchDecomposition G T' τ ∧ branchDecompWidth G T' τ ≤ k :=
  exists_branchDecomposition_of_exactTreeLabelling_of_isEfficient
    (singletonEdges_isEfficient hk) hcard hα
theorem exists_branchDecomposition_eq_branchWidth {G : Hypergraph α β}
    (hγ : 1 ≤ maxEdgeSize G) (hcard : 2 ≤ G.edgeSet.ncard) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → β),
      IsBranchDecomposition G T τ ∧ branchDecompWidth G T τ = branchWidth G := by
  let k₀ := max G.vertexSet.ncard (maxEdgeSize G)
  have hk₀ : maxEdgeSize G ≤ k₀ := le_max_right _ _
  have hno_tangle : ¬ ∃ 𝒯, IsTangle G (k₀ + 1) 𝒯 := by
    rintro ⟨𝒯, h𝒯⟩
    have h1 := h𝒯.order_le_ncard_vertexSet
    have h2 : G.vertexSet.ncard ≤ k₀ := le_max_left _ _
    omega
  have hno_bias : ¬ ∃ ℬ, BiasExtends G.edgeSet (edgeConnFunc G k₀) (singletonEdges G) ℬ :=
    (theorem_4_3_claim_1 hγ hk₀).not.2 hno_tangle
  obtain ⟨ι₀, _, T₀, α₀, hα₀⟩ := theorem_3_4_proof G.edgeSet_finite
    (isConnectivityFunction_edgeConnFunc G k₀) (singletonEdges_isEfficient hk₀) hno_bias
  obtain ⟨ι₁, _, T₁, τ₁, hbd₁, _⟩ :=
    exists_branchDecomposition_of_exactTreeLabelling hk₀ hcard hα₀
  have hne : {w : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → β),
      IsBranchDecomposition G T τ ∧ branchDecompWidth G T τ = w}.Nonempty :=
    ⟨branchDecompWidth G T₁ τ₁, ι₁, inferInstance, T₁, τ₁, hbd₁, rfl⟩
  exact Nat.sInf_mem hne
theorem isExactTreeLabelling_of_isBranchDecomposition [Fintype ι]
    {G : Hypergraph α β} {k : ℕ} {T : SimpleGraph ι} {τ : ι → β}
    (hbd : IsBranchDecomposition G T τ) (hw : branchDecompWidth G T τ ≤ k) :
    IsExactTreeLabelling G.edgeSet (edgeConnFunc G k) (singletonEdges G) T
      (fun v e ↦ τ '' (leafSet T \ treeComponent T v e)) := by
  classical
  have hT := hbd.isTernaryTree
  let α (v : ι) (e : Sym2 ι) : Set β :=
    τ '' (leafSet T \ treeComponent T v e)
  change IsExactTreeLabelling G.edgeSet (edgeConnFunc G k) (singletonEdges G) T α
  have hα_compl : ∀ u w : ι, T.Adj u w →
      α w s(u, w) = τ '' (leafSet T ∩ treeComponent T u s(u, w)) := by
    intro u w hadj
    dsimp [α]
    congr 1
    ext t
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    refine and_congr_right fun _ ↦ ?_
    have hiff := notMem_treeComponent_iff hT.isTree (x := t) hadj.symm
    simpa [treeComponent, Sym2.eq_swap] using hiff
  have hα_symm : ∀ u w : ι, T.Adj u w →
      α u s(u, w) = G.edgeSet \ α w s(u, w) := by
    intro u w hadj
    rw [hα_compl u w hadj]
    dsimp [α]
    ext x
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_inter_iff]
    constructor
    · rintro ⟨t, ⟨ht_leaf, ht_not⟩, rfl⟩
      refine ⟨hbd.bijOn.mapsTo ht_leaf, ?_⟩
      rintro ⟨t', ⟨ht'_leaf, ht'_c⟩, heq⟩
      have hteq : t' = t := hbd.bijOn.injOn ht'_leaf ht_leaf heq
      exact ht_not (hteq ▸ ht'_c)
    · rintro ⟨hxE, hnot⟩
      obtain ⟨t, ht_leaf, rfl⟩ := hbd.bijOn.surjOn hxE
      refine ⟨t, ⟨ht_leaf, ?_⟩, rfl⟩
      intro ht_c
      exact hnot ⟨t, ⟨ht_leaf, ht_c⟩, rfl⟩
  refine ⟨⟨hT, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u e he
    obtain ⟨w, hadj, rfl⟩ := isTreeIncidence_iff_exists_adj.1 he
    have hsubE : α u s(u, w) ⊆ G.edgeSet := by
      rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
      exact hbd.bijOn.mapsTo ht
    refine ⟨hsubE, ?_⟩
    have hbd_sub : branchEdgeBoundary G (α u s(u, w)) ⊆
        {v ∈ G.vertexSet | ∃ t₁ ∈ leafSet T, ∃ t₂ ∈ leafSet T,
          ¬ (T.deleteEdges {s(u, w)}).Reachable t₁ t₂ ∧ G.Inc (τ t₁) v ∧ G.Inc (τ t₂) v} := by
      rintro v ⟨hv, ⟨e₁, he₁, hinc₁⟩, ⟨e₂, he₂, hinc₂⟩⟩
      have he₂' : e₂ ∈ α w s(u, w) := by
        rw [Sym2.eq_swap, hα_symm w u hadj.symm, Sym2.eq_swap]
        exact he₂
      rw [hα_compl u w hadj] at he₂'
      obtain ⟨t₁, ⟨ht₁_leaf, ht₁_not⟩, rfl⟩ := he₁
      obtain ⟨t₂, ⟨ht₂_leaf, ht₂_c⟩, rfl⟩ := he₂'
      have ht₁_w : t₁ ∈ treeComponent T w s(w, u) :=
        (notMem_treeComponent_iff hT.isTree hadj).1 ht₁_not
      refine ⟨hv, t₁, ht₁_leaf, t₂, ht₂_leaf, ?_, hinc₁, hinc₂⟩
      rw [not_reachable_deleteEdges_iff_treeComponent hT.isTree hadj]
      exact Or.inr ⟨ht₁_w, ht₂_c⟩
    have hle_ord : (branchEdgeBoundary G (α u s(u, w))).ncard ≤ branchEdgeOrder G T τ s(u, w) :=
      Set.ncard_le_ncard hbd_sub (G.vertexSet_finite.subset fun _ h ↦ h.1)
    have hle_k : branchEdgeOrder G T τ s(u, w) ≤ k :=
      (branchEdgeOrder_le_branchDecompWidth (T.mem_edgeSet.2 hadj)).trans hw
    dsimp [edgeConnFunc, kappa0]
    omega
  · intro u w hadj
    exact hα_symm u w hadj
  · intro v e he hleaf
    obtain ⟨w, hadj, rfl⟩ := isTreeIncidence_iff_exists_adj.1 he
    right
    refine ⟨{τ v}, ⟨τ v, hbd.bijOn.mapsTo hleaf, rfl⟩, ?_⟩
    have hcomp := treeComponent_eq_singleton_of_isLeaf hT hadj hleaf
    dsimp [α]
    rw [hcomp]
    ext x
    simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨t, ⟨ht, _⟩, rfl⟩ | rfl)
      · exact hbd.bijOn.mapsTo ht
      · exact hbd.bijOn.mapsTo hleaf
    · intro hxE
      obtain ⟨t, ht, rfl⟩ := hbd.bijOn.surjOn hxE
      by_cases htv : t = v
      · exact Or.inr (congrArg τ htv)
      · exact Or.inl ⟨t, ⟨ht, htv⟩, rfl⟩
  · intro u f₁ f₂ f₃ hf₁ hf₂ hf₃ h12 h13 h23
    obtain ⟨w₁, hadj₁, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf₁
    obtain ⟨w₂, hadj₂, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf₂
    obtain ⟨w₃, hadj₃, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf₃
    have hw12 : w₁ ≠ w₂ := fun h ↦ h12 (by rw [h])
    have hw13 : w₁ ≠ w₃ := fun h ↦ h13 (by rw [h])
    have hw23 : w₂ ≠ w₃ := fun h ↦ h23 (by rw [h])
    have hu_not_leaf : ¬ IsLeaf T u := hT.not_isLeaf_of_isFork ⟨hf₁, hf₂, h12⟩
    have hiff : ∀ x, T.Adj u x ↔ x = w₁ ∨ x = w₂ ∨ x = w₃ := by
      obtain ⟨z₁, z₂, hwz₁, hwz₂, hz12, hiff₀⟩ := hT.exists_other_two_adj hu_not_leaf hadj₁
      intro x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_contra! hnot
        have hsub4 : ({w₁, w₂, w₃, x} : Finset ι) ⊆ T.neighborFinset u := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [mem_neighborFinset]
          rcases hy with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({w₁, w₂, w₃, x} : Finset ι).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;>
            simp [hw12, hw13, hw23, hnot.1.symm, hnot.2.1.symm, hnot.2.2.symm]
        have hcard3 : (T.neighborFinset u).card = 3 :=
          hT.degree_eq_three_of_not_isLeaf hu_not_leaf
        have := Finset.card_le_card hsub4
        omega
      · rintro (rfl | rfl | rfl) <;> assumption
    obtain ⟨hcomp_eq, _, _, _⟩ :=
      treeComponent_split_of_not_isLeaf hT hadj₁ hw12 hw13 hw23 hiff
    ext x
    simp only [Set.mem_union]
    constructor
    · rintro ((⟨t, ⟨ht, _⟩, rfl⟩ | ⟨t, ⟨ht, _⟩, rfl⟩) | ⟨t, ⟨ht, _⟩, rfl⟩) <;>
        exact hbd.bijOn.mapsTo ht
    · intro hxE
      obtain ⟨t, ht_leaf, rfl⟩ := hbd.bijOn.surjOn hxE
      by_cases ht₁ : t ∈ treeComponent T u s(u, w₁)
      · rw [hcomp_eq] at ht₁
        rcases ht₁ with (rfl | ht₂) | ht₃
        · exact (hu_not_leaf ht_leaf).elim
        · have ht_not₂ : t ∉ treeComponent T u s(u, w₂) := by
            intro hm
            exact (notMem_treeComponent_iff hT.isTree hadj₂).2 ht₂ hm
          exact Or.inl (Or.inr ⟨t, ⟨ht_leaf, ht_not₂⟩, rfl⟩)
        · have ht_not₃ : t ∉ treeComponent T u s(u, w₃) := by
            intro hm
            exact (notMem_treeComponent_iff hT.isTree hadj₃).2 ht₃ hm
          exact Or.inr ⟨t, ⟨ht_leaf, ht_not₃⟩, rfl⟩
      · exact Or.inl (Or.inl ⟨t, ⟨ht_leaf, ht₁⟩, rfl⟩)
  · intro u f₁ f₂ ⟨hf₁, hf₂, hne⟩
    obtain ⟨w₁, hadj₁, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf₁
    obtain ⟨w₂, hadj₂, rfl⟩ := isTreeIncidence_iff_exists_adj.1 hf₂
    have hw12 : w₁ ≠ w₂ := fun h ↦ hne (by rw [h])
    have hu_not_leaf : ¬ IsLeaf T u := hT.not_isLeaf_of_isFork ⟨hf₁, hf₂, hne⟩
    obtain ⟨z₁, z₂, hw₁z₁, hw₁z₂, hz12, hiff₁⟩ := hT.exists_other_two_adj hu_not_leaf hadj₁
    obtain ⟨hcomp_eq, _, _, _⟩ :=
      treeComponent_split_of_not_isLeaf hT hadj₁ hw₁z₁ hw₁z₂ hz12 hiff₁
    have hw₂_mem : w₂ = z₁ ∨ w₂ = z₂ := by
      rcases (hiff₁ w₂).1 hadj₂ with h | h | h
      · exact (hw12 h.symm).elim
      · exact Or.inl h
      · exact Or.inr h
    have hsub_comp : treeComponent T w₂ s(w₂, u) ⊆ treeComponent T u s(u, w₁) := by
      rw [hcomp_eq]
      rcases hw₂_mem with rfl | rfl
      · exact Set.subset_union_of_subset_left Set.subset_union_right _
      · exact Set.subset_union_right
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨t₁, ⟨ht₁_leaf, ht₁_not⟩, rfl⟩, ⟨t₂, ⟨ht₂_leaf, ht₂_not⟩, hτ_eq⟩⟩
    have hteq : t₁ = t₂ := hbd.bijOn.injOn ht₁_leaf ht₂_leaf hτ_eq.symm
    subst hteq
    have ht₁_w₂ : t₁ ∈ treeComponent T w₂ s(w₂, u) :=
      (notMem_treeComponent_iff hT.isTree hadj₂).1 ht₂_not
    exact ht₁_not (hsub_comp ht₁_w₂)
theorem theorem_4_3_claim_2 {G : Hypergraph α β} {k : ℕ}
    (hγ : 1 ≤ maxEdgeSize G) (hk : maxEdgeSize G ≤ k) :
    (∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
      IsExactTreeLabelling G.edgeSet (edgeConnFunc G k) (singletonEdges G) T α) ↔
      branchWidth G ≤ k := by
  classical
  constructor
  · rintro ⟨ι, _, T, α, hα⟩
    by_cases hcard : 2 ≤ G.edgeSet.ncard
    · obtain ⟨ι', _, T', τ, hbd, hw⟩ :=
        exists_branchDecomposition_of_exactTreeLabelling hk hcard hα
      have hmem : branchDecompWidth G T' τ ∈
          {w : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → β),
            IsBranchDecomposition G T τ ∧ branchDecompWidth G T τ = w} :=
        ⟨ι', inferInstance, T', τ, hbd, rfl⟩
      exact (Nat.sInf_le hmem).trans hw
    · rw [branchWidth_eq_zero_of_ncard_edgeSet_le_one (by omega)]
      exact Nat.zero_le k
  · intro hbw
    by_cases hcard : 2 ≤ G.edgeSet.ncard
    · obtain ⟨ι, _, T, τ, hbd, hw_eq⟩ := exists_branchDecomposition_eq_branchWidth hγ hcard
      exact ⟨ι, inferInstance, T, _,
        isExactTreeLabelling_of_isBranchDecomposition hbd (hw_eq.trans_le hbw)⟩
    · 
      obtain ⟨⟨e₀, he₀⟩, _⟩ := nonempty_of_one_le_maxEdgeSize hγ
      have hE_eq : G.edgeSet = {e₀} :=
        (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.2 he₀)
          (by rw [Set.ncard_singleton]; omega) G.edgeSet_finite).symm
      have hno_bias : ¬ ∃ ℬ, BiasExtends G.edgeSet (edgeConnFunc G k) (singletonEdges G) ℬ := by
        rintro ⟨ℬ, hbias, hsub⟩
        have hmem : G.edgeSet ∈ ℬ := hsub ⟨e₀, he₀, hE_eq.symm⟩
        exact hbias.union_ne hmem hmem hmem (by simp)
      exact theorem_3_4_proof G.edgeSet_finite (isConnectivityFunction_edgeConnFunc G k)
        (singletonEdges_isEfficient hk) hno_bias
theorem theorem_4_3_claim_3 {G : Hypergraph α β} {k : ℕ}
    (hγ : 1 ≤ maxEdgeSize G) (hk : maxEdgeSize G ≤ k) :
    (∃ 𝒯, IsTangle G (k + 1) 𝒯) ↔ k < branchWidth G := by
  have h35 := theorem_3_5_proof G.edgeSet_finite (isConnectivityFunction_edgeConnFunc G k)
    (singletonEdges_isEfficient hk)
  have hiff : (∃ ℬ, BiasExtends G.edgeSet (edgeConnFunc G k) (singletonEdges G) ℬ) ↔
      ¬ ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (α : ι → Sym2 ι → Set β),
        IsExactTreeLabelling G.edgeSet (edgeConnFunc G k) (singletonEdges G) T α := by
    rw [← not_iff_not, not_not, h35.1, h35.2]
  rw [← theorem_4_3_claim_1 hγ hk, hiff, theorem_4_3_claim_2 hγ hk, not_le]
theorem theorem_4_3_proof (G : Hypergraph α β)
    (h : ¬ (maxEdgeSize G = 0 ∧ G.vertexSet.Nonempty)) :
    max (branchWidth G) (maxEdgeSize G) = tangleNumber G := by
  by_cases hγ0 : maxEdgeSize G = 0
  · have hV : G.vertexSet = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 fun hne ↦ h ⟨hγ0, hne⟩
    rw [hγ0, branchWidth_eq_zero_of_maxEdgeSize_eq_zero hγ0, tangleNumber_eq_zero_iff.2 hV,
      max_self]
  · have hγ1 : 1 ≤ maxEdgeSize G := Nat.one_le_iff_ne_zero.2 hγ0
    have hγ_le_θ : maxEdgeSize G ≤ tangleNumber G := maxEdgeSize_le_tangleNumber G
    have hno_tangle_θ : ¬ ∃ 𝒯, IsTangle G (tangleNumber G + 1) 𝒯 := by
      rintro ⟨𝒯, h𝒯⟩
      have := h𝒯.le_tangleNumber
      omega
    have hβ_le_θ : branchWidth G ≤ tangleNumber G := by
      have := (theorem_4_3_claim_3 hγ1 hγ_le_θ).not.1 hno_tangle_θ
      omega
    have hmax_le : max (branchWidth G) (maxEdgeSize G) ≤ tangleNumber G :=
      max_le hβ_le_θ hγ_le_θ
    by_cases hγ_eq : tangleNumber G ≤ maxEdgeSize G
    · exact le_antisymm hmax_le (hγ_eq.trans (le_max_right _ _))
    · push Not at hγ_eq
      have hk : maxEdgeSize G ≤ tangleNumber G - 1 := by omega
      have h1 : 1 ≤ tangleNumber G := hγ1.trans hγ_le_θ
      obtain ⟨𝒯, h𝒯⟩ := exists_isTangle_of_le_tangleNumber h1 le_rfl
      have h𝒯' : IsTangle G ((tangleNumber G - 1) + 1) 𝒯 := by
        rwa [Nat.sub_add_cancel h1]
      have hlt : tangleNumber G - 1 < branchWidth G :=
        (theorem_4_3_claim_3 hγ1 hk).1 ⟨𝒯, h𝒯'⟩
      have hθ_le_β : tangleNumber G ≤ branchWidth G := by omega
      exact le_antisymm hmax_le (hθ_le_β.trans (le_max_left _ _))
end GraphMinor.GM10
end
section
namespace GraphMinor.GM10
open SimpleGraph Hypergraph
variable {α β ι ι' : Type}
theorem onTreePath_refl_left (T : SimpleGraph ι) (t₁ t₂ : ι) : OnTreePath T t₁ t₂ t₁ :=
  fun p _ ↦ p.start_mem_support
theorem onTreePath_self_iff {T : SimpleGraph ι} {t t' : ι} :
    OnTreePath T t t t' ↔ t' = t := by
  constructor
  · intro h
    have hm := h Walk.nil Walk.IsPath.nil
    simpa using hm
  · rintro rfl
    exact onTreePath_refl_left T t' t'
theorem mem_support_of_onTreePath {T : SimpleGraph ι} {t₁ t₂ t : ι}
    (h : OnTreePath T t₁ t₂ t) (w : T.Walk t₁ t₂) : t ∈ w.support := by
  classical
  exact Walk.support_bypass_subset_support w (h w.bypass (Walk.bypass_isPath w))
theorem onTreePath_iff_of_isPath {T : SimpleGraph ι} (hT : T.IsTree)
    {t₁ t₂ t : ι} {p : T.Walk t₁ t₂} (hp : p.IsPath) :
    OnTreePath T t₁ t₂ t ↔ t ∈ p.support := by
  constructor
  · intro h
    exact h p hp
  · intro ht q hq
    have hqp : q = p :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path t₁ t₂).elim ⟨q, hq⟩ ⟨p, hp⟩)
    rwa [hqp]
theorem eq_fst_or_eq_snd_of_mem_support_of_unique_adj {G : SimpleGraph ι} {v : ι}
    (huniq : ∀ w₁ w₂, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂)
    {a b : ι} {p : G.Walk a b} (hp : p.IsPath) (hv : v ∈ p.support) :
    v = a ∨ v = b := by
  induction p with
  | nil =>
    left
    simpa using hv
  | @cons a x b h₁ q ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv_q
    · exact Or.inl rfl
    · rcases ih hp.1 hv_q with rfl | rfl
      · cases q with
        | nil => exact Or.inr rfl
        | @cons _ y _ h₂ r =>
          have hay : a = y := huniq a y h₁.symm h₂
          subst hay
          exact (hp.2 (Walk.support_subset_support_cons r h₂ r.start_mem_support)).elim
      · exact Or.inr rfl
theorem eq_or_eq_of_onTreePath_of_unique_adj {T : SimpleGraph ι} (hconn : T.Connected) {v : ι}
    (huniq : ∀ w₁ w₂, T.Adj v w₁ → T.Adj v w₂ → w₁ = w₂)
    {a b : ι} (h : OnTreePath T a b v) : v = a ∨ v = b := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath a b
  exact eq_fst_or_eq_snd_of_mem_support_of_unique_adj huniq hp (h p hp)
theorem mem_treeComponent_of_onTreePath {T : SimpleGraph ι} {u : ι} {e : Sym2 ι}
    {a b x : ι} (ha : a ∈ treeComponent T u e) (hb : b ∈ treeComponent T u e)
    (h : OnTreePath T a b x) : x ∈ treeComponent T u e := by
  classical
  have hab : (T.deleteEdges {e}).Reachable a b := ha.symm.trans hb
  obtain ⟨w⟩ := hab
  have hx_map : x ∈ (w.mapLe (SimpleGraph.deleteEdges_le _)).support :=
    mem_support_of_onTreePath h _
  rw [Walk.support_map, List.mem_map] at hx_map
  obtain ⟨z, hz, rfl⟩ := hx_map
  exact ha.trans (Walk.reachable (w.takeUntil z hz))
theorem mem_treeComponent_left_or_right_of_onTreePath {T : SimpleGraph ι} (hT : T.IsTree)
    {u w a b x : ι} (hadj : T.Adj u w)
    (hx : x ∈ treeComponent T u s(u, w)) (h : OnTreePath T a b x) :
    a ∈ treeComponent T u s(u, w) ∨ b ∈ treeComponent T u s(u, w) := by
  by_contra! hnot
  have ha' : a ∈ treeComponent T w s(w, u) := (notMem_treeComponent_iff hT hadj).1 hnot.1
  have hb' : b ∈ treeComponent T w s(w, u) := (notMem_treeComponent_iff hT hadj).1 hnot.2
  have hx' : x ∈ treeComponent T w s(w, u) := mem_treeComponent_of_onTreePath ha' hb' h
  exact (notMem_treeComponent_iff hT hadj).2 hx' hx
theorem onTreePath_of_mem_treeComponent {T : SimpleGraph ι} (hT : T.IsTree)
    {u w a b : ι} (hadj : T.Adj u w)
    (ha : a ∈ treeComponent T u s(u, w)) (hb : b ∈ treeComponent T w s(w, u)) :
    OnTreePath T a b u := by
  intro p hp
  have hnot_reach : ¬ (T.deleteEdges {s(u, w)}).Reachable a b :=
    (not_reachable_deleteEdges_iff_treeComponent hT hadj).2 (Or.inl ⟨ha, hb⟩)
  have he_mem : s(u, w) ∈ p.edges := by
    by_contra he_not
    apply hnot_reach
    exact ⟨p.toDeleteEdges {s(u, w)} fun e he hmem ↦ by
      rw [Set.mem_singleton_iff] at hmem
      exact he_not (hmem ▸ he)⟩
  exact Walk.fst_mem_support_of_mem_edges p he_mem
theorem isConvex_exists_onTreePath {T : SimpleGraph ι} (hT : T.IsTree) {S : Set ι}
    {a b c : ι}
    (ha : ∃ t₁ ∈ S, ∃ t₂ ∈ S, OnTreePath T t₁ t₂ a)
    (hb : ∃ t₁ ∈ S, ∃ t₂ ∈ S, OnTreePath T t₁ t₂ b)
    (hc : OnTreePath T a b c) :
    ∃ t₁ ∈ S, ∃ t₂ ∈ S, OnTreePath T t₁ t₂ c := by
  by_cases hca : c = a
  · subst hca; exact ha
  · obtain ⟨p, hp⟩ := hT.connected.exists_isPath c a
    cases p with
    | nil => exact (hca rfl).elim
    | @cons _ w _ hadj q =>
      obtain ⟨hq, hc_not_q⟩ := (Walk.cons_isPath_iff hadj q).1 hp
      have ha_comp : a ∈ treeComponent T w s(w, c) :=
        (mem_treeComponent_iff_notMem_support hT hadj.symm hq).2 hc_not_q
      have hb_comp : b ∈ treeComponent T c s(c, w) := by
        rw [← notMem_treeComponent_iff hT hadj.symm]
        intro hb_w
        have hc_w : c ∈ treeComponent T w s(w, c) :=
          mem_treeComponent_of_onTreePath ha_comp hb_w hc
        exact (notMem_treeComponent_iff hT hadj).2 hc_w Reachable.rfl
      obtain ⟨t₁, ht₁S, t₂, ht₂S, ht12⟩ := ha
      obtain ⟨t₃, ht₃S, t₄, ht₄S, ht34⟩ := hb
      obtain ⟨s₁, hs₁S, hs₁_w⟩ : ∃ s₁ ∈ S, s₁ ∈ treeComponent T w s(w, c) := by
        rcases mem_treeComponent_left_or_right_of_onTreePath hT hadj.symm ha_comp ht12 with h1 | h2
        · exact ⟨t₁, ht₁S, h1⟩
        · exact ⟨t₂, ht₂S, h2⟩
      obtain ⟨s₂, hs₂S, hs₂_c⟩ : ∃ s₂ ∈ S, s₂ ∈ treeComponent T c s(c, w) := by
        rcases mem_treeComponent_left_or_right_of_onTreePath hT hadj hb_comp ht34 with h3 | h4
        · exact ⟨t₃, ht₃S, h3⟩
        · exact ⟨t₄, ht₄S, h4⟩
      exact ⟨s₂, hs₂S, s₁, hs₁S, onTreePath_of_mem_treeComponent hT hadj hs₂_c hs₁_w⟩
theorem IsTreeDecomposition.nonempty [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ) :
    Nonempty ι :=
  h.isTree.connected.nonempty
theorem IsTreeDecomposition.vertex_mem_iff [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ) {v : α} :
    v ∈ G.vertexSet ↔ ∃ t : ι, v ∈ (τ t).vertexSet := by
  rw [← h.biUnion_eq]
  simp [Hypergraph.biUnion]
theorem IsTreeDecomposition.edge_mem_iff [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ) {e : β} :
    e ∈ G.edgeSet ↔ ∃ t : ι, e ∈ (τ t).edgeSet := by
  rw [← h.biUnion_eq]
  simp [Hypergraph.biUnion]
theorem IsTreeDecomposition.inc_iff [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ) {e : β} {v : α} :
    G.Inc e v ↔ ∃ t : ι, (τ t).Inc e v := by
  rw [← h.biUnion_eq]
  simp [Hypergraph.biUnion]
theorem IsTreeDecomposition.eq_of_edge_mem [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    {t t' : ι} {e : β} (ht : e ∈ (τ t).edgeSet) (ht' : e ∈ (τ t').edgeSet) :
    t = t' := by
  by_contra hne
  have hemp := h.edgeSet_inter_eq hne
  have hmem : e ∈ (τ t ∩ τ t').edgeSet := ⟨ht, ht'⟩
  rw [hemp] at hmem
  exact hmem
theorem IsTreeDecomposition.inc_iff_of_edge_mem [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    {t : ι} {e : β} (ht : e ∈ (τ t).edgeSet) {v : α} :
    (τ t).Inc e v ↔ G.Inc e v :=
  inc_iff_of_le (h.le t) ht
theorem IsTreeDecomposition.ends_subset_vertexSet_of_edge_mem [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    {t : ι} {e : β} (ht : e ∈ (τ t).edgeSet) :
    G.ends e ⊆ (τ t).vertexSet :=
  fun _ hv ↦ (τ t).vertex_mem_of_inc ((h.inc_iff_of_edge_mem ht).2 hv)
theorem ncard_vertexSet_le_treeDecompWidthPlusOne [Fintype ι]
    (τ : ι → Hypergraph α β) (t : ι) :
    (τ t).vertexSet.ncard ≤ treeDecompWidthPlusOne τ :=
  le_csSup (Set.finite_range _).bddAbove ⟨t, rfl⟩
theorem treeDecompWidthPlusOne_le_iff [Fintype ι] [Nonempty ι]
    {τ : ι → Hypergraph α β} {k : ℕ} :
    treeDecompWidthPlusOne τ ≤ k ↔ ∀ t : ι, (τ t).vertexSet.ncard ≤ k := by
  constructor
  · intro hk t
    exact (ncard_vertexSet_le_treeDecompWidthPlusOne τ t).trans hk
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact h t
theorem isTreeDecomposition_trivial (G : Hypergraph α β) :
    IsTreeDecomposition G (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ G) where
  isTree := by
    refine ⟨Connected.mk fun u v ↦ Subsingleton.elim u v ▸ Reachable.rfl, ?_⟩
    intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons hadj _ => exact hadj
  le _ := le_rfl
  biUnion_eq := by
    apply Hypergraph.ext <;> ext x <;> simp [Hypergraph.biUnion]
  edgeSet_inter_eq t₁ t₂ hne := (hne (Subsingleton.elim t₁ t₂)).elim
  inter_le _ _ _ _ := inter_le_left le_rfl le_rfl
theorem treeDecompWidthPlusOne_trivial (G : Hypergraph α β) :
    treeDecompWidthPlusOne (fun _ : Fin 1 ↦ G) = G.vertexSet.ncard := by
  refine le_antisymm ?_
    (ncard_vertexSet_le_treeDecompWidthPlusOne (fun _ : Fin 1 ↦ G) (0 : Fin 1))
  rw [treeDecompWidthPlusOne_le_iff]
  intro _
  exact le_rfl
theorem exists_treeDecomposition_eq_treeWidthPlusOne (G : Hypergraph α β) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → Hypergraph α β),
      IsTreeDecomposition G T τ ∧ treeDecompWidthPlusOne τ = treeWidthPlusOne G := by
  let S : Set ℕ := {w : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
    (τ : ι → Hypergraph α β), IsTreeDecomposition G T τ ∧ treeDecompWidthPlusOne τ = w}
  have hne : S.Nonempty := ⟨G.vertexSet.ncard, Fin 1, inferInstance, ⊥, fun _ ↦ G,
    isTreeDecomposition_trivial G, treeDecompWidthPlusOne_trivial G⟩
  exact Nat.sInf_mem hne
theorem treeWidthPlusOne_le_ncard_vertexSet (G : Hypergraph α β) :
    treeWidthPlusOne G ≤ G.vertexSet.ncard := by
  simpa [treeDecompWidthPlusOne_trivial] using
    treeWidthPlusOne_le_of_isTreeDecomposition (isTreeDecomposition_trivial G)
theorem maxEdgeSize_le_treeDecompWidthPlusOne [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ) :
    maxEdgeSize G ≤ treeDecompWidthPlusOne τ := by
  rw [maxEdgeSize_le_iff]
  intro e he
  obtain ⟨t, ht⟩ := h.edge_mem_iff.1 he
  have hsub := h.ends_subset_vertexSet_of_edge_mem ht
  exact (Set.ncard_le_ncard hsub (τ t).vertexSet_finite).trans
    (ncard_vertexSet_le_treeDecompWidthPlusOne τ t)
theorem maxEdgeSize_le_treeWidthPlusOne (G : Hypergraph α β) :
    maxEdgeSize G ≤ treeWidthPlusOne G := by
  obtain ⟨ι, _, T, τ, h, hw⟩ := exists_treeDecomposition_eq_treeWidthPlusOne G
  rw [← hw]
  exact maxEdgeSize_le_treeDecompWidthPlusOne h
theorem treeWidthPlusOne_eq_zero_iff {G : Hypergraph α β} :
    treeWidthPlusOne G = 0 ↔ G.vertexSet = ∅ := by
  constructor
  · intro h0
    obtain ⟨ι, _, T, τ, h, hw⟩ := exists_treeDecomposition_eq_treeWidthPlusOne G
    rw [h0] at hw
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hv
    obtain ⟨t, ht⟩ := h.vertex_mem_iff.1 hv
    have hle := (ncard_vertexSet_le_treeDecompWidthPlusOne τ t).trans hw.le
    have hemp : (τ t).vertexSet = ∅ :=
      (Set.ncard_eq_zero (τ t).vertexSet_finite).1 (Nat.le_zero.1 hle)
    rw [hemp] at ht
    exact ht
  · intro hemp
    have hle := treeWidthPlusOne_le_ncard_vertexSet G
    rw [hemp, Set.ncard_empty, Nat.le_zero] at hle
    exact hle
theorem one_le_treeWidthPlusOne_of_nonempty {G : Hypergraph α β} (h : G.vertexSet.Nonempty) :
    1 ≤ treeWidthPlusOne G := by
  have hne : treeWidthPlusOne G ≠ 0 := by
    rw [ne_eq, treeWidthPlusOne_eq_zero_iff]
    exact h.ne_empty
  omega
def attachLeaf (T : SimpleGraph ι) (t₀ : ι) : SimpleGraph (Option ι) where
  Adj a b :=
    match a, b with
    | some x, some y => T.Adj x y
    | some x, none => x = t₀
    | none, some y => y = t₀
    | none, none => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by rintro (_ | x) <;> simp⟩
def attachLeafSomeHom (T : SimpleGraph ι) (t₀ : ι) : T →g attachLeaf T t₀ where
  toFun := Option.some
  map_rel' h := h
def projAttach (t₀ : ι) : Option ι → ι
  | some x => x
  | none => t₀
theorem adj_attachLeaf_none_iff {T : SimpleGraph ι} {t₀ : ι} {w : Option ι} :
    (attachLeaf T t₀).Adj none w ↔ w = some t₀ := by
  cases w <;> simp [attachLeaf]
theorem isTree_attachLeaf [Fintype ι] {T : SimpleGraph ι} (hT : T.IsTree) (t₀ : ι) :
    (attachLeaf T t₀).IsTree := by
  classical
  have hconn : (attachLeaf T t₀).Connected := by
    refine Connected.mk fun a b ↦ ?_
    have hreach : ∀ x : Option ι, (attachLeaf T t₀).Reachable (some t₀) x := by
      rintro (_ | x)
      · exact Adj.reachable (show (attachLeaf T t₀).Adj (some t₀) none from rfl)
      · obtain ⟨w⟩ := hT.connected t₀ x
        exact ⟨w.map (attachLeafSomeHom T t₀)⟩
    exact (hreach a).symm.trans (hreach b)
  let equivEdge : (attachLeaf T t₀).edgeSet ≃ Option T.edgeSet :=
    { toFun := fun e ↦
        if h : none ∈ e.1 then none
        else some ⟨e.1.map (fun x ↦ x.getD t₀), by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a b =>
          cases a with
          | none => exact (h (Sym2.mem_mk_left _ _)).elim
          | some x =>
            cases b with
            | none => exact (h (Sym2.mem_mk_right _ _)).elim
            | some y => exact he⟩
      invFun := fun o ↦
        match o with
        | none => ⟨s(some t₀, none), show (attachLeaf T t₀).Adj (some t₀) none from rfl⟩
        | some e => ⟨e.1.map Option.some, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ x y =>
            exact he⟩
      left_inv := by
        rintro ⟨e, he⟩
        ext
        induction e using Sym2.ind with | _ a b =>
        cases a with
        | none =>
          cases b with
          | none => exact he.elim
          | some y =>
            have hy : y = t₀ := he
            subst hy
            simp [Sym2.eq_swap]
        | some x =>
          cases b with
          | none =>
            have hx : x = t₀ := he
            subst hx
            simp
          | some y =>
            have hnot : ¬ (none : Option ι) ∈ s(some x, some y) := by simp
            simp [hnot]
      right_inv := by
        rintro (_ | ⟨e, he⟩)
        · simp
        · ext
          induction e using Sym2.ind with | _ x y =>
          have hnot : ¬ (none : Option ι) ∈ s(some x, some y) := by simp
          simp [hnot] }
  have hedge : Nat.card (attachLeaf T t₀).edgeSet = Nat.card T.edgeSet + 1 := by
    rw [Nat.card_congr equivEdge, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card]
  have hcardT : Nat.card T.edgeSet + 1 = Nat.card ι :=
    (isTree_iff_connected_and_card.1 hT).2
  refine isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩
  rw [hedge, hcardT, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
def toSomeWalk (T : SimpleGraph ι) (t₀ : ι) :
    ∀ a : Option ι, (attachLeaf T t₀).Walk a (some (projAttach t₀ a))
  | some _ => Walk.nil
  | none => Walk.cons (show (attachLeaf T t₀).Adj none (some t₀) from rfl) Walk.nil
theorem projAttach_mem_toSomeWalk {T : SimpleGraph ι} {t₀ : ι} {a z : Option ι}
    (hz : z ∈ (toSomeWalk T t₀ a).support) :
    projAttach t₀ z = projAttach t₀ a := by
  cases a with
  | none =>
    dsimp only [toSomeWalk, projAttach] at hz ⊢
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rfl
  | some x =>
    dsimp only [toSomeWalk, projAttach] at hz ⊢
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    rfl
theorem onTreePath_projAttach_of_some {T : SimpleGraph ι} {t₀ : ι} {a b : Option ι} {t : ι}
    (h : OnTreePath (attachLeaf T t₀) a b (some t)) :
    OnTreePath T (projAttach t₀ a) (projAttach t₀ b) t := by
  intro p hp
  let w : (attachLeaf T t₀).Walk a b :=
    (toSomeWalk T t₀ a).append
      ((p.map (attachLeafSomeHom T t₀)).append (toSomeWalk T t₀ b).reverse)
  have hm : some t ∈ w.support := mem_support_of_onTreePath h w
  rcases (Walk.mem_support_append_iff _ _).1 hm with h1 | h2
  · have heq := projAttach_mem_toSomeWalk h1
    change t = projAttach t₀ a at heq
    rw [heq]
    exact p.start_mem_support
  · rcases (Walk.mem_support_append_iff _ _).1 h2 with h3 | h4
    · have h3' : some t ∈ List.map (attachLeafSomeHom T t₀) p.support :=
        Walk.support_map (attachLeafSomeHom T t₀) p ▸ h3
      obtain ⟨z, hz, hzeq⟩ := List.mem_map.1 h3'
      exact Option.some.inj hzeq ▸ hz
    · have h4' : some t ∈ (toSomeWalk T t₀ b).support.reverse :=
        Walk.support_reverse (toSomeWalk T t₀ b) ▸ h4
      have heq := projAttach_mem_toSomeWalk (List.mem_reverse.1 h4')
      change t = projAttach t₀ b at heq
      rw [heq]
      exact p.end_mem_support
theorem isLeaf_attachLeaf_none [Fintype ι] (T : SimpleGraph ι) (t₀ : ι) :
    IsLeaf (attachLeaf T t₀) none := by
  classical
  unfold IsLeaf
  rw [← ncard_neighborSet]
  have hset : (attachLeaf T t₀).neighborSet none = {some t₀} := by
    ext w
    simp [mem_neighborSet, adj_attachLeaf_none_iff]
  rw [hset, Set.ncard_singleton]
theorem isLeaf_attachLeaf_some_iff [Fintype ι] {T : SimpleGraph ι} {t₀ x : ι} (hne : x ≠ t₀) :
    IsLeaf (attachLeaf T t₀) (some x) ↔ IsLeaf T x := by
  classical
  unfold IsLeaf
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have hset : (attachLeaf T t₀).neighborSet (some x) = Option.some '' T.neighborSet x := by
    ext w
    cases w with
    | none =>
      simp [mem_neighborSet, attachLeaf, hne]
    | some y =>
      simp [mem_neighborSet, attachLeaf]
  rw [hset, Set.ncard_image_of_injective _ (Option.some_injective ι)]
def isoSet (G : Hypergraph α β) : Set α :=
  {v ∈ G.vertexSet | ∀ e, ¬ G.Inc e v}
theorem isoSet_finite (G : Hypergraph α β) : (isoSet G).Finite :=
  G.vertexSet_finite.subset fun _ h ↦ h.1
theorem deleteVertices_deleteVertices_singleton (G : Hypergraph α β) (X : Set α) (v : α) :
    (G.deleteVertices X).deleteVertices {v} = G.deleteVertices (insert v X) := by
  apply Hypergraph.ext <;> ext x <;> simp [Hypergraph.deleteVertices] <;> tauto
theorem deleteVertices_edgeSet_of_isolated {G : Hypergraph α β} {X : Set α}
    (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v) :
    (G.deleteVertices X).edgeSet = G.edgeSet := by
  ext e
  simp only [Hypergraph.deleteVertices, Set.mem_sep_iff, and_iff_left_iff_imp]
  intro _ v hv
  exact hX v hv e
theorem deleteVertices_inc_of_isolated {G : Hypergraph α β} {X : Set α}
    (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v) (e : β) (u : α) :
    (G.deleteVertices X).Inc e u ↔ G.Inc e u := by
  simp only [Hypergraph.deleteVertices, and_iff_left_iff_imp]
  intro _ w hw
  exact hX w hw e
theorem deleteVertices_ends_of_isolated {G : Hypergraph α β} {X : Set α}
    (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v) (e : β) :
    (G.deleteVertices X).ends e = G.ends e := by
  ext u
  exact deleteVertices_inc_of_isolated hX e u
theorem maxEdgeSize_deleteVertices_of_isolated {G : Hypergraph α β} {X : Set α}
    (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v) :
    maxEdgeSize (G.deleteVertices X) = maxEdgeSize G := by
  have hedge : ∀ e, edgeSize (G.deleteVertices X) e = edgeSize G e := by
    intro e
    simp only [edgeSize, deleteVertices_ends_of_isolated hX]
  simp only [maxEdgeSize, deleteVertices_edgeSet_of_isolated hX]
  congr 1
  ext n
  simp [hedge]
theorem isBranchDecomposition_deleteVertices_iff [Fintype ι] {G : Hypergraph α β} {X : Set α}
    (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v) {T : SimpleGraph ι} {τ : ι → β} :
    IsBranchDecomposition (G.deleteVertices X) T τ ↔ IsBranchDecomposition G T τ := by
  constructor <;> rintro ⟨hT, hbij⟩ <;> refine ⟨hT, ?_⟩
  · rwa [deleteVertices_edgeSet_of_isolated hX] at hbij
  · rwa [deleteVertices_edgeSet_of_isolated hX]
theorem branchEdgeOrder_deleteVertices_of_isolated [Fintype ι] {G : Hypergraph α β} {X : Set α}
    (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v) (T : SimpleGraph ι) (τ : ι → β) (e : Sym2 ι) :
    branchEdgeOrder (G.deleteVertices X) T τ e = branchEdgeOrder G T τ e := by
  simp only [branchEdgeOrder]
  congr 1
  ext v
  simp only [Set.mem_sep_iff]
  constructor
  · rintro ⟨⟨hv, _⟩, t₁, ht₁, t₂, ht₂, hnr, hinc₁, hinc₂⟩
    exact ⟨hv, t₁, ht₁, t₂, ht₂, hnr,
      (deleteVertices_inc_of_isolated hX _ _).1 hinc₁,
      (deleteVertices_inc_of_isolated hX _ _).1 hinc₂⟩
  · rintro ⟨hv, t₁, ht₁, t₂, ht₂, hnr, hinc₁, hinc₂⟩
    exact ⟨⟨hv, fun hvX ↦ hX v hvX (τ t₁) hinc₁⟩, t₁, ht₁, t₂, ht₂, hnr,
      (deleteVertices_inc_of_isolated hX _ _).2 hinc₁,
      (deleteVertices_inc_of_isolated hX _ _).2 hinc₂⟩
theorem branchDecompWidth_deleteVertices_of_isolated [Fintype ι] {G : Hypergraph α β} {X : Set α}
    (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v) (T : SimpleGraph ι) (τ : ι → β) :
    branchDecompWidth (G.deleteVertices X) T τ = branchDecompWidth G T τ := by
  simp only [branchDecompWidth]
  congr 1
  ext n
  simp [branchEdgeOrder_deleteVertices_of_isolated hX]
theorem branchWidth_deleteVertices_of_isolated {G : Hypergraph α β} {X : Set α}
    (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v) :
    branchWidth (G.deleteVertices X) = branchWidth G := by
  simp only [branchWidth, isBranchDecomposition_deleteVertices_iff hX,
    branchDecompWidth_deleteVertices_of_isolated hX]
theorem exists_inc_deleteVertices_isoSet {G : Hypergraph α β} {v : α}
    (hv : v ∈ (G.deleteVertices (isoSet G)).vertexSet) :
    ∃ e, (G.deleteVertices (isoSet G)).Inc e v := by
  rcases hv with ⟨hvG, hv_not_iso⟩
  rw [isoSet, Set.mem_sep_iff, not_and_or] at hv_not_iso
  rcases hv_not_iso with hnot | hinc
  · exact (hnot hvG).elim
  · push Not at hinc
    obtain ⟨e, he⟩ := hinc
    exact ⟨e, (deleteVertices_inc_of_isolated (fun _ h ↦ h.2) e v).2 he⟩
theorem IsTreeDecomposition.deleteVertices_of_isolated [Fintype ι] {G : Hypergraph α β}
    {X : Set α} (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v)
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ) :
    IsTreeDecomposition (G.deleteVertices X) T (fun t ↦ (τ t).deleteVertices X) := by
  have hX_sub : ∀ t, ∀ v ∈ X, ∀ e, ¬ (τ t).Inc e v :=
    fun t v hv e hinc ↦ hX v hv e (inc_of_le (h.le t) hinc)
  have hle_del : ∀ t : ι, (τ t).deleteVertices X ≤ G.deleteVertices X := by
    intro t
    refine (le_iff_of_le ((deleteVertices_le (τ t) X).trans (h.le t)) (deleteVertices_le G X)).2
      ⟨Set.sdiff_subset_sdiff (h.le t).vertexSet_subset subset_rfl, ?_⟩
    rw [deleteVertices_edgeSet_of_isolated (hX_sub t), deleteVertices_edgeSet_of_isolated hX]
    exact (h.le t).edgeSet_subset
  refine ⟨h.isTree, hle_del, ?_, ?_, ?_⟩
  · apply Hypergraph.ext <;> ext x
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      change (∃ i, x ∈ (τ i).vertexSet ∧ x ∉ X) ↔ x ∈ G.vertexSet ∧ x ∉ X
      rw [exists_and_right, ← h.vertex_mem_iff]
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
        deleteVertices_edgeSet_of_isolated hX, deleteVertices_edgeSet_of_isolated (hX_sub _),
        ← h.edge_mem_iff]
    · simp only [Hypergraph.biUnion, Finset.mem_univ, true_and,
        deleteVertices_inc_of_isolated hX, deleteVertices_inc_of_isolated (hX_sub _),
        ← h.inc_iff]
  · intro t₁ t₂ hne
    change ((τ t₁).deleteVertices X).edgeSet ∩ ((τ t₂).deleteVertices X).edgeSet = ∅
    rw [deleteVertices_edgeSet_of_isolated (hX_sub t₁),
      deleteVertices_edgeSet_of_isolated (hX_sub t₂)]
    exact h.edgeSet_inter_eq hne
  · intro t₁ t₃ t₂ hp
    have hle := h.inter_le hp
    refine (le_iff_of_le (GM10.inter_le (hle_del t₁) (hle_del t₂)) (hle_del t₃)).2 ⟨?_, ?_⟩
    · intro v ⟨⟨hv1, hvX⟩, ⟨hv2, _⟩⟩
      exact ⟨hle.vertexSet_subset ⟨hv1, hv2⟩, hvX⟩
    · change ((τ t₁).deleteVertices X).edgeSet ∩ ((τ t₂).deleteVertices X).edgeSet ⊆
        ((τ t₃).deleteVertices X).edgeSet
      rw [deleteVertices_edgeSet_of_isolated (hX_sub t₁),
        deleteVertices_edgeSet_of_isolated (hX_sub t₂),
        deleteVertices_edgeSet_of_isolated (hX_sub t₃)]
      exact hle.edgeSet_subset
theorem treeWidthPlusOne_deleteVertices_le_of_isolated {G : Hypergraph α β} {X : Set α}
    (hX : ∀ v ∈ X, ∀ e, ¬ G.Inc e v) :
    treeWidthPlusOne (G.deleteVertices X) ≤ treeWidthPlusOne G := by
  obtain ⟨ι, _, T, τ, h, hw⟩ := exists_treeDecomposition_eq_treeWidthPlusOne G
  have : Nonempty ι := h.nonempty
  refine (treeWidthPlusOne_le_of_isTreeDecomposition (h.deleteVertices_of_isolated hX)).trans ?_
  rw [← hw, treeDecompWidthPlusOne_le_iff]
  intro t
  refine (Set.ncard_le_ncard Set.sdiff_subset (τ t).vertexSet_finite).trans
    (ncard_vertexSet_le_treeDecompWidthPlusOne τ t)
theorem treeWidthPlusOne_le_max_deleteVertices_singleton {G : Hypergraph α β} {v : α}
    (hvG : v ∈ G.vertexSet) (hiso : ∀ e, ¬ G.Inc e v) :
    treeWidthPlusOne G ≤ max (treeWidthPlusOne (G.deleteVertices {v})) 1 := by
  obtain ⟨ι, _, T, τ, h, hw⟩ :=
    exists_treeDecomposition_eq_treeWidthPlusOne (G.deleteVertices {v})
  obtain ⟨t₀⟩ := h.nonempty
  let τ' : Option ι → Hypergraph α β
    | some t => τ t
    | none => vertexHypergraph v
  have hX : ∀ w ∈ ({v} : Set α), ∀ e, ¬ G.Inc e w := by
    rintro w rfl e; exact hiso e
  have hv_not_τ : ∀ t : ι, v ∉ (τ t).vertexSet := by
    intro t hv_mem
    exact (h.le t).vertexSet_subset hv_mem |>.2 (Set.mem_singleton v)
  have hle_G : ∀ x : Option ι, τ' x ≤ G := by
    rintro (_ | t)
    · exact vertexHypergraph_le hvG
    · exact (h.le t).trans (deleteVertices_le G {v})
  have hτ' : IsTreeDecomposition G (attachLeaf T t₀) τ' := by
    refine ⟨isTree_attachLeaf h.isTree t₀, hle_G, ?_, ?_, ?_⟩
    · apply Hypergraph.ext <;> ext x
      · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
        constructor
        · rintro ⟨a, hx⟩
          exact (hle_G a).vertexSet_subset hx
        · intro hxG
          by_cases hxv : x = v
          · exact ⟨none, by simp [τ', vertexHypergraph, hxv]⟩
          · have hx' : x ∈ (G.deleteVertices {v}).vertexSet := ⟨hxG, hxv⟩
            obtain ⟨t, ht⟩ := h.vertex_mem_iff.1 hx'
            exact ⟨some t, ht⟩
      · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
        constructor
        · rintro ⟨a, he⟩
          exact (hle_G a).edgeSet_subset he
        · intro heG
          rw [← deleteVertices_edgeSet_of_isolated hX] at heG
          obtain ⟨t, ht⟩ := h.edge_mem_iff.1 heG
          exact ⟨some t, ht⟩
      · simp only [Hypergraph.biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, hinc⟩
          exact inc_of_le (hle_G a) hinc
        · intro hincG
          rw [← deleteVertices_inc_of_isolated hX] at hincG
          obtain ⟨t, ht⟩ := h.inc_iff.1 hincG
          exact ⟨some t, ht⟩
    · rintro (_ | t₁) (_ | t₂) hne
      · exact (hne rfl).elim
      · exact Set.empty_inter _
      · exact Set.inter_empty _
      · exact h.edgeSet_inter_eq (fun h ↦ hne (congrArg Option.some h))
    · rintro (_ | t₁) c (_ | t₂) hp
      · have hc : c = none := onTreePath_self_iff.1 hp
        subst hc
        exact GM10.inter_le_left (hle_G none) (hle_G none)
      · have hbot : τ' none ∩ τ' (some t₂) = ⊥ := by
          apply Hypergraph.ext <;> ext x
          · simp only [τ', vertexHypergraph, inter_vertexSet, Set.mem_inter_iff,
              Set.mem_singleton_iff, bot_vertexSet, Set.mem_empty_iff_false, iff_false]
            rintro ⟨rfl, hx⟩
            exact hv_not_τ t₂ hx
          · simp [τ', vertexHypergraph]
          · simp [τ', vertexHypergraph]
        rw [hbot]
        exact bot_le
      · have hbot : τ' (some t₁) ∩ τ' none = ⊥ := by
          apply Hypergraph.ext <;> ext x
          · simp only [τ', vertexHypergraph, inter_vertexSet, Set.mem_inter_iff,
              Set.mem_singleton_iff, bot_vertexSet, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hx, rfl⟩
            exact hv_not_τ t₁ hx
          · simp [τ', vertexHypergraph]
          · simp [τ', vertexHypergraph]
        rw [hbot]
        exact bot_le
      · cases c with
        | none =>
          rcases eq_or_eq_of_onTreePath_of_unique_adj (isTree_attachLeaf h.isTree t₀).connected
            (fun w₁ w₂ h₁ h₂ ↦ (adj_attachLeaf_none_iff.1 h₁).trans
              (adj_attachLeaf_none_iff.1 h₂).symm) hp with h1 | h2
          · exact nomatch h1
          · exact nomatch h2
        | some t₃ =>
          exact h.inter_le (onTreePath_projAttach_of_some hp)
  refine (treeWidthPlusOne_le_of_isTreeDecomposition hτ').trans ?_
  rw [← hw, treeDecompWidthPlusOne_le_iff]
  rintro (_ | t)
  · simp [τ', vertexHypergraph]
  · exact (ncard_vertexSet_le_treeDecompWidthPlusOne τ t).trans (le_max_left _ _)
theorem treeWidthPlusOne_le_max_deleteVertices_isoSet (G : Hypergraph α β) :
    treeWidthPlusOne G ≤ max (treeWidthPlusOne (G.deleteVertices (isoSet G))) 1 := by
  suffices ∀ (X : Set α), X.Finite → X ⊆ isoSet G →
      treeWidthPlusOne G ≤ max (treeWidthPlusOne (G.deleteVertices X)) 1 from
    this (isoSet G) (isoSet_finite G) subset_rfl
  intro X hXfin
  induction X, hXfin using Set.Finite.induction_on with
  | empty =>
    intro _
    have heq : G.deleteVertices ∅ = G := by
      apply Hypergraph.ext <;> ext x <;> simp [Hypergraph.deleteVertices]
    rw [heq]
    exact le_max_left _ _
  | @insert v S hvS _ ih =>
    intro hsub
    have hS_sub : S ⊆ isoSet G := (Set.subset_insert v S).trans hsub
    have hv_iso : v ∈ isoSet G := hsub (Set.mem_insert v S)
    have hstep1 := ih hS_sub
    have hv_mem : v ∈ (G.deleteVertices S).vertexSet := ⟨hv_iso.1, hvS⟩
    have hv_iso' : ∀ e, ¬ (G.deleteVertices S).Inc e v := fun e hinc ↦ hv_iso.2 e hinc.1
    have hstep2 := treeWidthPlusOne_le_max_deleteVertices_singleton hv_mem hv_iso'
    rw [deleteVertices_deleteVertices_singleton] at hstep2
    omega
theorem branchWidth_and_treeWidthPlusOne_of_maxEdgeSize_eq_zero {G : Hypergraph α β}
    (hγ : maxEdgeSize G = 0) (hne : G.vertexSet.Nonempty) :
    branchWidth G = 0 ∧ treeWidthPlusOne G = 1 := by
  refine ⟨branchWidth_eq_zero_of_maxEdgeSize_eq_zero hγ, ?_⟩
  have hge : 1 ≤ treeWidthPlusOne G := one_le_treeWidthPlusOne_of_nonempty hne
  have hiso_eq : isoSet G = G.vertexSet := by
    ext v
    simp only [isoSet, Set.mem_sep_iff, and_iff_left_iff_imp]
    intro _ e hinc
    exact maxEdgeSize_eq_zero_iff.1 hγ e (G.edge_mem_of_inc hinc) v hinc
  have hemp : (G.deleteVertices (isoSet G)).vertexSet = ∅ := by
    change G.vertexSet \ isoSet G = ∅
    rw [hiso_eq, Set.sdiff_self]
  have htw0 : treeWidthPlusOne (G.deleteVertices (isoSet G)) = 0 :=
    treeWidthPlusOne_eq_zero_iff.2 hemp
  have hle := treeWidthPlusOne_le_max_deleteVertices_isoSet G
  rw [htw0] at hle
  omega
theorem treeWidthPlusOne_le_maxEdgeSize_of_ncard_edgeSet_le_one {G : Hypergraph α β}
    (hγ : 1 ≤ maxEdgeSize G) (hcard : G.edgeSet.ncard ≤ 1) :
    treeWidthPlusOne G ≤ maxEdgeSize G := by
  obtain ⟨⟨e₀, he₀⟩, _⟩ := nonempty_of_one_le_maxEdgeSize hγ
  have he_eq : ∀ e ∈ G.edgeSet, e = e₀ := by
    intro e he
    by_contra hne
    have hsub : ({e, e₀} : Set β) ⊆ G.edgeSet := by
      rintro x (rfl | rfl) <;> assumption
    have h2 : ({e, e₀} : Set β).ncard = 2 := Set.ncard_pair hne
    have hle := Set.ncard_le_ncard hsub G.edgeSet_finite
    omega
  have hsub_ends : (G.deleteVertices (isoSet G)).vertexSet ⊆ G.ends e₀ := by
    intro v hv
    obtain ⟨e, hinc⟩ := exists_inc_deleteVertices_isoSet hv
    have he_mem : e ∈ G.edgeSet := G.edge_mem_of_inc hinc.1
    rw [← he_eq e he_mem]
    exact hinc.1
  have htw_del : treeWidthPlusOne (G.deleteVertices (isoSet G)) ≤ maxEdgeSize G :=
    (treeWidthPlusOne_le_ncard_vertexSet _).trans
      ((Set.ncard_le_ncard hsub_ends (ends_finite G e₀)).trans (edgeSize_le_maxEdgeSize he₀))
  have hle := treeWidthPlusOne_le_max_deleteVertices_isoSet G
  omega
def branchInternalBag [Fintype ι] (G : Hypergraph α β) (T : SimpleGraph ι) (τ : ι → β)
    (t : ι) : Set α :=
  {v ∈ G.vertexSet | ∃ t₁ ∈ leafSet T, ∃ t₂ ∈ leafSet T,
    G.Inc (τ t₁) v ∧ G.Inc (τ t₂) v ∧ OnTreePath T t₁ t₂ t}
theorem branchInternalBag_eq_ends_of_isLeaf [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β} (hT : IsTernaryTree T) {t : ι} (ht : IsLeaf T t) :
    branchInternalBag G T τ t = G.ends (τ t) := by
  ext v
  simp only [branchInternalBag, Hypergraph.ends, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, t₁, _, t₂, _, hinc₁, hinc₂, hp⟩
    obtain ⟨w₀, _, hw₀_uniq⟩ := hT.exists_adj_of_isLeaf ht
    have huniq : ∀ w₁ w₂, T.Adj t w₁ → T.Adj t w₂ → w₁ = w₂ :=
      fun w₁ w₂ h₁ h₂ ↦ (hw₀_uniq w₁ h₁).trans (hw₀_uniq w₂ h₂).symm
    rcases eq_or_eq_of_onTreePath_of_unique_adj hT.isTree.connected huniq hp with rfl | rfl
    · exact hinc₁
    · exact hinc₂
  · intro hinc
    exact ⟨G.vertex_mem_of_inc hinc, t, ht, t, ht, hinc, hinc, onTreePath_refl_left T t t⟩
noncomputable def branchToTreeBag [Fintype ι] (G : Hypergraph α β) (T : SimpleGraph ι)
    (τ : ι → β) (t : ι) : Hypergraph α β where
  vertexSet := branchInternalBag G T τ t
  edgeSet := {e ∈ G.edgeSet | IsLeaf T t ∧ e = τ t}
  Inc e v := IsLeaf T t ∧ e = τ t ∧ G.Inc e v
  vertex_mem_of_inc e v h := by
    rcases h with ⟨ht, rfl, hinc⟩
    exact ⟨G.vertex_mem_of_inc hinc, t, ht, t, ht, hinc, hinc, onTreePath_refl_left T t t⟩
  edge_mem_of_inc e v h := ⟨G.edge_mem_of_inc h.2.2, h.1, h.2.1⟩
  vertexSet_finite := G.vertexSet_finite.subset fun _ h ↦ h.1
  edgeSet_finite := G.edgeSet_finite.subset fun _ h ↦ h.1
theorem branchToTreeBag_le [Fintype ι] {G : Hypergraph α β} {T : SimpleGraph ι} {τ : ι → β}
    (t : ι) : branchToTreeBag G T τ t ≤ G where
  vertexSet_subset _ h := h.1
  edgeSet_subset _ he := he.1
  ends_eq e he := by
    rcases he with ⟨_, ht, rfl⟩
    ext v
    simp [Hypergraph.ends, branchToTreeBag, ht]
theorem isTreeDecomposition_branchToTreeBag [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β}
    (hno_iso : ∀ v ∈ G.vertexSet, ∃ e, G.Inc e v)
    (hbd : IsBranchDecomposition G T τ) :
    IsTreeDecomposition G T (branchToTreeBag G T τ) where
  isTree := hbd.isTernaryTree.isTree
  le := branchToTreeBag_le
  biUnion_eq := by
    apply Hypergraph.ext <;> ext x
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨t, ht⟩
        exact ht.1
      · intro hxG
        obtain ⟨e, hinc⟩ := hno_iso x hxG
        obtain ⟨t, ht_leaf, rfl⟩ := hbd.bijOn.surjOn (G.edge_mem_of_inc hinc)
        exact ⟨t, hxG, t, ht_leaf, t, ht_leaf, hinc, hinc, onTreePath_refl_left T t t⟩
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨t, ht⟩
        exact ht.1
      · intro heG
        obtain ⟨t, ht_leaf, rfl⟩ := hbd.bijOn.surjOn heG
        exact ⟨t, heG, ht_leaf, rfl⟩
    · simp only [Hypergraph.biUnion, Finset.mem_univ, true_and, branchToTreeBag]
      constructor
      · rintro ⟨_, _, _, hinc⟩
        exact hinc
      · intro hincG
        obtain ⟨t, ht_leaf, rfl⟩ := hbd.bijOn.surjOn (G.edge_mem_of_inc hincG)
        exact ⟨t, ht_leaf, rfl, hincG⟩
  edgeSet_inter_eq t₁ t₂ hne := by
    ext e
    simp only [inter_edgeSet, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h₁, rfl⟩, ⟨_, h₂, heq⟩⟩
    exact hne (hbd.bijOn.injOn h₁ h₂ heq)
  inter_le {a c b} hp := by
    refine (le_iff_of_le (GM10.inter_le (branchToTreeBag_le a) (branchToTreeBag_le b))
      (branchToTreeBag_le c)).2 ⟨?_, ?_⟩
    · intro v ⟨hva, hvb⟩
      have hconv := isConvex_exists_onTreePath hbd.isTernaryTree.isTree
        (S := {t ∈ leafSet T | G.Inc (τ t) v})
        (by obtain ⟨_, t₁, ht₁, t₂, ht₂, hi₁, hi₂, hpa⟩ := hva
            exact ⟨t₁, ⟨ht₁, hi₁⟩, t₂, ⟨ht₂, hi₂⟩, hpa⟩)
        (by obtain ⟨_, t₃, ht₃, t₄, ht₄, hi₃, hi₄, hpb⟩ := hvb
            exact ⟨t₃, ⟨ht₃, hi₃⟩, t₄, ⟨ht₄, hi₄⟩, hpb⟩)
        hp
      obtain ⟨s₁, ⟨hs₁, his₁⟩, s₂, ⟨hs₂, his₂⟩, hpc⟩ := hconv
      exact ⟨hva.1, s₁, hs₁, s₂, hs₂, his₁, his₂, hpc⟩
    · rintro e ⟨⟨heG, ha, rfl⟩, ⟨_, hb, heq⟩⟩
      have hab : a = b := hbd.bijOn.injOn ha hb heq
      subst hab
      have hca : c = a := onTreePath_self_iff.1 hp
      subst hca
      exact ⟨heG, ha, rfl⟩
theorem two_mul_ncard_branchInternalBag_le [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β} (hbd : IsBranchDecomposition G T τ)
    {t : ι} (ht : ¬ IsLeaf T t) :
    2 * (branchInternalBag G T τ t).ncard ≤ 3 * branchDecompWidth G T τ := by
  have hT := hbd.isTernaryTree
  obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, hiff⟩ := hT.exists_three_adj_of_not_isLeaf ht
  have hadj₁ : T.Adj t w₁ := (hiff w₁).2 (Or.inl rfl)
  have hadj₂ : T.Adj t w₂ := (hiff w₂).2 (Or.inr (Or.inl rfl))
  have hadj₃ : T.Adj t w₃ := (hiff w₃).2 (Or.inr (Or.inr rfl))
  let E_edge : Sym2 ι → Set α := fun e ↦
    {v ∈ G.vertexSet | ∃ t₁ ∈ leafSet T, ∃ t₂ ∈ leafSet T,
      ¬ (T.deleteEdges {e}).Reachable t₁ t₂ ∧ G.Inc (τ t₁) v ∧ G.Inc (τ t₂) v}
  let B₁ := E_edge s(t, w₁)
  let B₂ := E_edge s(t, w₂)
  let B₃ := E_edge s(t, w₃)
  have hB_fin : ∀ e, (E_edge e).Finite :=
    fun _ ↦ G.vertexSet_finite.subset fun _ h ↦ h.1
  have hB₁_le : B₁.ncard ≤ branchDecompWidth G T τ :=
    branchEdgeOrder_le_branchDecompWidth ((T.mem_edgeSet).2 hadj₁)
  have hB₂_le : B₂.ncard ≤ branchDecompWidth G T τ :=
    branchEdgeOrder_le_branchDecompWidth ((T.mem_edgeSet).2 hadj₂)
  have hB₃_le : B₃.ncard ≤ branchDecompWidth G T τ :=
    branchEdgeOrder_le_branchDecompWidth ((T.mem_edgeSet).2 hadj₃)
  obtain ⟨hsplit₁, _, _, _⟩ := treeComponent_split_of_not_isLeaf hT hadj₁ hw12 hw13 hw23 hiff
  obtain ⟨hsplit₂, _, _, _⟩ := treeComponent_split_of_not_isLeaf hT hadj₂ hw12.symm hw23 hw13
    (fun x ↦ by rw [hiff]; tauto)
  obtain ⟨hsplit₃, _, _, _⟩ := treeComponent_split_of_not_isLeaf hT hadj₃ hw13.symm hw23.symm hw12
    (fun x ↦ by rw [hiff]; tauto)
  have hmem_three : ∀ x : ι, x ≠ t →
      x ∈ treeComponent T w₁ s(w₁, t) ∨
      x ∈ treeComponent T w₂ s(w₂, t) ∨
      x ∈ treeComponent T w₃ s(w₃, t) := by
    intro x hxt
    by_cases hx₁ : x ∈ treeComponent T w₁ s(w₁, t)
    · exact Or.inl hx₁
    · have hx_in : x ∈ treeComponent T t s(t, w₁) :=
        (notMem_treeComponent_iff hT.isTree hadj₁.symm).1 hx₁
      rw [hsplit₁] at hx_in
      rcases hx_in with (rfl | hx₂) | hx₃
      · exact (hxt rfl).elim
      · exact Or.inr (Or.inl hx₂)
      · exact Or.inr (Or.inr hx₃)
  have hmem_B : ∀ {w : ι} (hadj : T.Adj t w) {v : α} {t₁ t₂ : ι},
      v ∈ G.vertexSet → t₁ ∈ leafSet T → t₂ ∈ leafSet T →
      G.Inc (τ t₁) v → G.Inc (τ t₂) v →
      t₁ ∈ treeComponent T w s(w, t) → t₂ ∈ treeComponent T t s(t, w) →
      v ∈ E_edge s(t, w) := by
    intro w hadj v t₁ t₂ hvG ht₁ ht₂ hi₁ hi₂ hcomp₁ hcomp₂
    refine ⟨hvG, t₁, ht₁, t₂, ht₂, ?_, hi₁, hi₂⟩
    exact (not_reachable_deleteEdges_iff_treeComponent hT.isTree hadj).2 (Or.inr ⟨hcomp₁, hcomp₂⟩)
  have hsub_two : branchInternalBag G T τ t ⊆ (B₁ ∩ B₂) ∪ (B₁ ∩ B₃) ∪ (B₂ ∩ B₃) := by
    rintro v ⟨hvG, t₁, ht₁, t₂, ht₂, hi₁, hi₂, hp⟩
    have ht₁_ne : t₁ ≠ t := fun h ↦ ht (h ▸ ht₁)
    have ht₂_ne : t₂ ≠ t := fun h ↦ ht (h ▸ ht₂)
    have hnot_same : ∀ {w : ι}, T.Adj t w →
        ¬ (t₁ ∈ treeComponent T w s(w, t) ∧ t₂ ∈ treeComponent T w s(w, t)) := by
      rintro w hadj ⟨h1, h2⟩
      have ht_mem : t ∈ treeComponent T w s(w, t) := mem_treeComponent_of_onTreePath h1 h2 hp
      exact (notMem_treeComponent_iff hT.isTree hadj).2 ht_mem Reachable.rfl
    have hc₁_in_2 : treeComponent T w₁ s(w₁, t) ⊆ treeComponent T t s(t, w₂) := by
      rw [hsplit₂]; exact Set.subset_union_of_subset_left Set.subset_union_right _
    have hc₁_in_3 : treeComponent T w₁ s(w₁, t) ⊆ treeComponent T t s(t, w₃) := by
      rw [hsplit₃]; exact Set.subset_union_of_subset_left Set.subset_union_right _
    have hc₂_in_1 : treeComponent T w₂ s(w₂, t) ⊆ treeComponent T t s(t, w₁) := by
      rw [hsplit₁]; exact Set.subset_union_of_subset_left Set.subset_union_right _
    have hc₂_in_3 : treeComponent T w₂ s(w₂, t) ⊆ treeComponent T t s(t, w₃) := by
      rw [hsplit₃]; exact Set.subset_union_right
    have hc₃_in_1 : treeComponent T w₃ s(w₃, t) ⊆ treeComponent T t s(t, w₁) := by
      rw [hsplit₁]; exact Set.subset_union_right
    have hc₃_in_2 : treeComponent T w₃ s(w₃, t) ⊆ treeComponent T t s(t, w₂) := by
      rw [hsplit₂]; exact Set.subset_union_right
    rcases hmem_three t₁ ht₁_ne with h1_1 | h1_2 | h1_3 <;>
      rcases hmem_three t₂ ht₂_ne with h2_1 | h2_2 | h2_3
    · exact (hnot_same hadj₁ ⟨h1_1, h2_1⟩).elim
    · exact Or.inl (Or.inl ⟨hmem_B hadj₁ hvG ht₁ ht₂ hi₁ hi₂ h1_1 (hc₂_in_1 h2_2),
        hmem_B hadj₂ hvG ht₂ ht₁ hi₂ hi₁ h2_2 (hc₁_in_2 h1_1)⟩)
    · exact Or.inl (Or.inr ⟨hmem_B hadj₁ hvG ht₁ ht₂ hi₁ hi₂ h1_1 (hc₃_in_1 h2_3),
        hmem_B hadj₃ hvG ht₂ ht₁ hi₂ hi₁ h2_3 (hc₁_in_3 h1_1)⟩)
    · exact Or.inl (Or.inl ⟨hmem_B hadj₁ hvG ht₂ ht₁ hi₂ hi₁ h2_1 (hc₂_in_1 h1_2),
        hmem_B hadj₂ hvG ht₁ ht₂ hi₁ hi₂ h1_2 (hc₁_in_2 h2_1)⟩)
    · exact (hnot_same hadj₂ ⟨h1_2, h2_2⟩).elim
    · exact Or.inr ⟨hmem_B hadj₂ hvG ht₁ ht₂ hi₁ hi₂ h1_2 (hc₃_in_2 h2_3),
        hmem_B hadj₃ hvG ht₂ ht₁ hi₂ hi₁ h2_3 (hc₂_in_3 h1_2)⟩
    · exact Or.inl (Or.inr ⟨hmem_B hadj₁ hvG ht₂ ht₁ hi₂ hi₁ h2_1 (hc₃_in_1 h1_3),
        hmem_B hadj₃ hvG ht₁ ht₂ hi₁ hi₂ h1_3 (hc₁_in_3 h2_1)⟩)
    · exact Or.inr ⟨hmem_B hadj₂ hvG ht₂ ht₁ hi₂ hi₁ h2_2 (hc₃_in_2 h1_3),
        hmem_B hadj₃ hvG ht₁ ht₂ hi₁ hi₂ h1_3 (hc₂_in_3 h2_2)⟩
    · exact (hnot_same hadj₃ ⟨h1_3, h2_3⟩).elim
  let U₂ := (B₁ ∩ B₂) ∪ (B₁ ∩ B₃) ∪ (B₂ ∩ B₃)
  have hB₁_fin := hB_fin s(t, w₁)
  have hB₂_fin := hB_fin s(t, w₂)
  have hB₃_fin := hB_fin s(t, w₃)
  have hU₂_fin : U₂.Finite :=
    ((hB₁_fin.inter_of_left B₂).union (hB₁_fin.inter_of_left B₃)).union
      (hB₂_fin.inter_of_left B₃)
  have hbag_le_U₂ : (branchInternalBag G T τ t).ncard ≤ U₂.ncard :=
    Set.ncard_le_ncard hsub_two hU₂_fin
  have h12 := Set.ncard_union_add_ncard_inter B₁ B₂ hB₁_fin hB₂_fin
  have h123 := Set.ncard_union_add_ncard_inter (B₁ ∪ B₂) B₃ (hB₁_fin.union hB₂_fin) hB₃_fin
  have hinter_distrib : (B₁ ∪ B₂) ∩ B₃ = (B₁ ∩ B₃) ∪ (B₂ ∩ B₃) :=
    Set.union_inter_distrib_right B₁ B₂ B₃
  rw [hinter_distrib] at h123
  have hU₂_split := Set.ncard_union_add_ncard_inter (B₁ ∩ B₂) ((B₁ ∩ B₃) ∪ (B₂ ∩ B₃))
    (hB₁_fin.inter_of_left B₂) ((hB₁_fin.inter_of_left B₃).union (hB₂_fin.inter_of_left B₃))
  have hU₂_eq : (B₁ ∩ B₂) ∪ ((B₁ ∩ B₃) ∪ (B₂ ∩ B₃)) = U₂ := (Set.union_assoc _ _ _).symm
  rw [hU₂_eq] at hU₂_split
  have h3_split := Set.ncard_union_add_ncard_inter (B₁ ∩ B₃) (B₂ ∩ B₃)
    (hB₁_fin.inter_of_left B₃) (hB₂_fin.inter_of_left B₃)
  have hsub_union : U₂ ⊆ (B₁ ∪ B₂) ∪ B₃ := by
    rintro x ((⟨hx1, _⟩ | ⟨hx1, _⟩) | ⟨hx2, _⟩)
    · exact Or.inl (Or.inl hx1)
    · exact Or.inl (Or.inl hx1)
    · exact Or.inl (Or.inr hx2)
  have hU₂_le_union : U₂.ncard ≤ ((B₁ ∪ B₂) ∪ B₃).ncard :=
    Set.ncard_le_ncard hsub_union ((hB₁_fin.union hB₂_fin).union hB₃_fin)
  omega
theorem treeDecompWidthPlusOne_branchToTreeBag_le [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β} (hbd : IsBranchDecomposition G T τ) :
    treeDecompWidthPlusOne (branchToTreeBag G T τ) ≤
      max (3 * branchDecompWidth G T τ / 2) (maxEdgeSize G) := by
  have : Nonempty ι := hbd.isTernaryTree.isTree.connected.nonempty
  rw [treeDecompWidthPlusOne_le_iff]
  intro t
  change (branchInternalBag G T τ t).ncard ≤
    max (3 * branchDecompWidth G T τ / 2) (maxEdgeSize G)
  by_cases ht : IsLeaf T t
  · rw [branchInternalBag_eq_ends_of_isLeaf hbd.isTernaryTree ht]
    have he_mem : τ t ∈ G.edgeSet := hbd.bijOn.mapsTo ht
    exact (edgeSize_le_maxEdgeSize he_mem).trans (le_max_right _ _)
  · have hle := two_mul_ncard_branchInternalBag_le hbd ht
    have hdiv : (branchInternalBag G T τ t).ncard ≤ 3 * branchDecompWidth G T τ / 2 := by omega
    exact hdiv.trans (le_max_left _ _)
theorem two_mul_treeDecompWidthPlusOne_branchToTreeBag_le [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → β} (hbd : IsBranchDecomposition G T τ) :
    2 * treeDecompWidthPlusOne (branchToTreeBag G T τ) ≤
      3 * max (branchDecompWidth G T τ) (maxEdgeSize G) := by
  have hle := treeDecompWidthPlusOne_branchToTreeBag_le hbd
  have h1 : 3 * branchDecompWidth G T τ / 2 ≤ 3 * max (branchDecompWidth G T τ) (maxEdgeSize G) / 2 := by
    have : branchDecompWidth G T τ ≤ max (branchDecompWidth G T τ) (maxEdgeSize G) := le_max_left _ _
    omega
  have h2 : maxEdgeSize G ≤ max (branchWidth G) (maxEdgeSize G) ∨
      maxEdgeSize G ≤ max (branchDecompWidth G T τ) (maxEdgeSize G) :=
    Or.inr (le_max_right _ _)
  rcases h2 with _ | h2'
  · omega
  · omega
theorem treeWidthPlusOne_le_max_branchWidth_maxEdgeSize (G : Hypergraph α β) :
    treeWidthPlusOne G ≤ max (max (3 * branchWidth G / 2) (maxEdgeSize G)) 1 := by
  by_cases hγ : maxEdgeSize G = 0
  · by_cases hV : G.vertexSet.Nonempty
    · rw [(branchWidth_and_treeWidthPlusOne_of_maxEdgeSize_eq_zero hγ hV).2]
      exact le_max_right _ _
    · rw [Set.not_nonempty_iff_eq_empty] at hV
      rw [treeWidthPlusOne_eq_zero_iff.2 hV]
      exact Nat.zero_le _
  · have hγ1 : 1 ≤ maxEdgeSize G := Nat.one_le_iff_ne_zero.2 hγ
    by_cases hcard : G.edgeSet.ncard ≤ 1
    · exact (treeWidthPlusOne_le_maxEdgeSize_of_ncard_edgeSet_le_one hγ1 hcard).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · push Not at hcard
      let H := G.deleteVertices (isoSet G)
      have hiso : ∀ v ∈ isoSet G, ∀ e, ¬ G.Inc e v := fun _ hv ↦ hv.2
      have hγH : maxEdgeSize H = maxEdgeSize G := maxEdgeSize_deleteVertices_of_isolated hiso
      have hbwH : branchWidth H = branchWidth G := branchWidth_deleteVertices_of_isolated hiso
      have hcardH : H.edgeSet.ncard = G.edgeSet.ncard := by
        rw [deleteVertices_edgeSet_of_isolated hiso]
      obtain ⟨ι, _, T, τ, hbd, hw⟩ :=
        exists_branchDecomposition_eq_branchWidth (hγH.symm ▸ hγ1) (hcardH.symm ▸ hcard)
      have htdH : IsTreeDecomposition H T (branchToTreeBag H T τ) :=
        isTreeDecomposition_branchToTreeBag (fun _ hv ↦ exists_inc_deleteVertices_isoSet hv) hbd
      have hleH : treeWidthPlusOne H ≤ max (3 * branchWidth G / 2) (maxEdgeSize G) := by
        have hbound := (treeWidthPlusOne_le_of_isTreeDecomposition htdH).trans
          (treeDecompWidthPlusOne_branchToTreeBag_le hbd)
        rwa [hw, hbwH, hγH] at hbound
      exact (treeWidthPlusOne_le_max_deleteVertices_isoSet G).trans
        (max_le_max hleH le_rfl)
theorem two_mul_treeWidthPlusOne_le_three_mul_max {G : Hypergraph α β}
    (h : 1 ≤ maxEdgeSize G ∨ G.vertexSet = ∅) :
    2 * treeWidthPlusOne G ≤ 3 * max (branchWidth G) (maxEdgeSize G) := by
  rcases h with hγ | hemp
  · by_cases hcard : G.edgeSet.ncard ≤ 1
    · have hle := treeWidthPlusOne_le_maxEdgeSize_of_ncard_edgeSet_le_one hγ hcard
      have hmax : maxEdgeSize G ≤ max (branchWidth G) (maxEdgeSize G) := le_max_right _ _
      omega
    · push Not at hcard
      let H := G.deleteVertices (isoSet G)
      have hiso : ∀ v ∈ isoSet G, ∀ e, ¬ G.Inc e v := fun _ hv ↦ hv.2
      have hγH : maxEdgeSize H = maxEdgeSize G := maxEdgeSize_deleteVertices_of_isolated hiso
      have hbwH : branchWidth H = branchWidth G := branchWidth_deleteVertices_of_isolated hiso
      have hcardH : H.edgeSet.ncard = G.edgeSet.ncard := by
        rw [deleteVertices_edgeSet_of_isolated hiso]
      obtain ⟨ι, _, T, τ, hbd, hw⟩ :=
        exists_branchDecomposition_eq_branchWidth (hγH.symm ▸ hγ) (hcardH.symm ▸ hcard)
      have htdH : IsTreeDecomposition H T (branchToTreeBag H T τ) :=
        isTreeDecomposition_branchToTreeBag (fun _ hv ↦ exists_inc_deleteVertices_isoSet hv) hbd
      have hleH : treeWidthPlusOne H ≤ treeDecompWidthPlusOne (branchToTreeBag H T τ) :=
        treeWidthPlusOne_le_of_isTreeDecomposition htdH
      have hboundH := two_mul_treeDecompWidthPlusOne_branchToTreeBag_le hbd
      rw [hw, hbwH, hγH] at hboundH
      have hleG : treeWidthPlusOne G ≤ max (treeWidthPlusOne H) 1 :=
        treeWidthPlusOne_le_max_deleteVertices_isoSet G
      have hmax : maxEdgeSize G ≤ max (branchWidth G) (maxEdgeSize G) := le_max_right _ _
      omega
  · rw [treeWidthPlusOne_eq_zero_iff.2 hemp]
    omega
end GraphMinor.GM10
end
section
namespace GraphMinor.GM10
open SimpleGraph Hypergraph
variable {α β ι : Type}
theorem deleteEdges_singleton_eq_self {H : Hypergraph α β} {e : β} (he : e ∉ H.edgeSet) :
    H.deleteEdges {e} = H := by
  apply Hypergraph.ext <;> ext x
  · rfl
  · simp only [Hypergraph.deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro hx rfl
    exact he hx
  · simp only [Hypergraph.deleteEdges, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro hinc rfl
    exact he (H.edge_mem_of_inc hinc)
theorem attachLeaf_edge_isTreeDecomposition [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    {t₀ : ι} {e : β} (ht₀ : e ∈ (τ t₀).edgeSet) :
    let τ' : Option ι → Hypergraph α β
      | some t => (τ t).deleteEdges {e}
      | none => edgeHypergraph G e
    IsTreeDecomposition G (attachLeaf T t₀) τ' ∧
      treeDecompWidthPlusOne τ' ≤ treeDecompWidthPlusOne τ := by
  intro τ'
  have heG : e ∈ G.edgeSet := (h.le t₀).edgeSet_subset ht₀
  have hends_sub : G.ends e ⊆ (τ t₀).vertexSet := h.ends_subset_vertexSet_of_edge_mem ht₀
  have hle_G : ∀ a : Option ι, τ' a ≤ G := by
    rintro (_ | t)
    · exact edgeHypergraph_le heG
    · exact (deleteEdges_le (τ t) {e}).trans (h.le t)
  refine ⟨⟨isTree_attachLeaf h.isTree t₀, hle_G, ?_, ?_, ?_⟩, ?_⟩
  · apply Hypergraph.ext <;> ext x
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨a, hx⟩
        exact (hle_G a).vertexSet_subset hx
      · intro hxG
        obtain ⟨t, ht⟩ := h.vertex_mem_iff.1 hxG
        exact ⟨some t, ht⟩
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨a, hx⟩
        exact (hle_G a).edgeSet_subset hx
      · intro hxG
        by_cases hxe : x = e
        · subst hxe
          exact ⟨none, Set.mem_singleton x⟩
        · obtain ⟨t, ht⟩ := h.edge_mem_iff.1 hxG
          exact ⟨some t, ht, hxe⟩
    · simp only [Hypergraph.biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, hinc⟩
        exact inc_of_le (hle_G a) hinc
      · intro hincG
        by_cases hxe : x = e
        · subst hxe
          exact ⟨none, rfl, hincG⟩
        · obtain ⟨t, ht⟩ := h.inc_iff.1 hincG
          exact ⟨some t, ht, hxe⟩
  · rintro (_ | t₁) (_ | t₂) hne
    · exact (hne rfl).elim
    · ext f
      simp only [τ', edgeHypergraph, Hypergraph.deleteEdges, inter_edgeSet, Set.mem_inter_iff,
        Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, _, hne_f⟩
      exact hne_f rfl
    · ext f
      simp only [τ', edgeHypergraph, Hypergraph.deleteEdges, inter_edgeSet, Set.mem_inter_iff,
        Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hne_f⟩, rfl⟩
      exact hne_f rfl
    · ext f
      simp only [τ', Hypergraph.deleteEdges, inter_edgeSet, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hf₁, _⟩, ⟨hf₂, _⟩⟩
      have hmem : f ∈ (τ t₁ ∩ τ t₂).edgeSet := ⟨hf₁, hf₂⟩
      rw [h.edgeSet_inter_eq (fun h ↦ hne (congrArg Option.some h))] at hmem
      exact hmem
  · rintro (_ | t₁) c (_ | t₂) hp
    · have hc : c = none := onTreePath_self_iff.1 hp
      subst hc
      exact GM10.inter_le_left (hle_G none) (hle_G none)
    · refine (le_iff_of_le (GM10.inter_le (hle_G none) (hle_G (some t₂))) (hle_G c)).2 ⟨?_, ?_⟩
      · cases c with
        | none =>
          exact Set.inter_subset_left
        | some t₃ =>
          have hpT : OnTreePath T t₀ t₂ t₃ := onTreePath_projAttach_of_some hp
          have hleT := (h.inter_le hpT).vertexSet_subset
          intro v ⟨hv₁, hv₂⟩
          exact hleT ⟨hends_sub hv₁, hv₂⟩
      · intro f ⟨hf₁, _, hne_f⟩
        exact (hne_f hf₁).elim
    · refine (le_iff_of_le (GM10.inter_le (hle_G (some t₁)) (hle_G none)) (hle_G c)).2 ⟨?_, ?_⟩
      · cases c with
        | none =>
          exact Set.inter_subset_right
        | some t₃ =>
          have hpT : OnTreePath T t₁ t₀ t₃ := onTreePath_projAttach_of_some hp
          have hleT := (h.inter_le hpT).vertexSet_subset
          intro v ⟨hv₁, hv₂⟩
          exact hleT ⟨hv₁, hends_sub hv₂⟩
      · intro f ⟨⟨_, hne_f⟩, hf₂⟩
        exact (hne_f hf₂).elim
    · cases c with
      | none =>
        rcases eq_or_eq_of_onTreePath_of_unique_adj (isTree_attachLeaf h.isTree t₀).connected
          (fun w₁ w₂ h₁ h₂ ↦ (adj_attachLeaf_none_iff.1 h₁).trans
            (adj_attachLeaf_none_iff.1 h₂).symm) hp with h1 | h2
        · exact nomatch h1
        · exact nomatch h2
      | some t₃ =>
        have hpT : OnTreePath T t₁ t₂ t₃ := onTreePath_projAttach_of_some hp
        have hleT := h.inter_le hpT
        refine (le_iff_of_le (GM10.inter_le (hle_G (some t₁)) (hle_G (some t₂)))
          (hle_G (some t₃))).2 ⟨hleT.vertexSet_subset, ?_⟩
        rintro f ⟨⟨hf₁, hfe⟩, ⟨hf₂, _⟩⟩
        exact ⟨hleT.edgeSet_subset ⟨hf₁, hf₂⟩, hfe⟩
  · have : Nonempty ι := h.nonempty
    rw [treeDecompWidthPlusOne_le_iff]
    rintro (_ | t)
    · exact (Set.ncard_le_ncard hends_sub (τ t₀).vertexSet_finite).trans
        (ncard_vertexSet_le_treeDecompWidthPlusOne τ t₀)
    · exact ncard_vertexSet_le_treeDecompWidthPlusOne τ t
theorem theorem_5_1_claim_1 [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ) :
    ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ' : ι' → Hypergraph α β),
      IsTreeDecomposition G T' τ' ∧
      treeDecompWidthPlusOne τ' ≤ treeDecompWidthPlusOne τ ∧
      (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T', τ' t = edgeHypergraph G e) ∧
      (∀ t ∉ leafSet T', (τ' t).edgeSet = ∅) := by
  classical
  have hmain : ∀ (k : ℕ) (ι₀ : Type) [Fintype ι₀] (T₀ : SimpleGraph ι₀)
      (τ₀ : ι₀ → Hypergraph α β),
      IsTreeDecomposition G T₀ τ₀ →
      {e ∈ G.edgeSet | ¬ ∃ t ∈ leafSet T₀, τ₀ t = edgeHypergraph G e}.ncard = k →
      ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ' : ι' → Hypergraph α β),
        IsTreeDecomposition G T' τ' ∧
        treeDecompWidthPlusOne τ' ≤ treeDecompWidthPlusOne τ₀ ∧
        ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T', τ' t = edgeHypergraph G e := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro ι₀ _ T₀ τ₀ h₀ hcard
      let B : Set β := {e ∈ G.edgeSet | ¬ ∃ t ∈ leafSet T₀, τ₀ t = edgeHypergraph G e}
      have hB_fin : B.Finite := G.edgeSet_finite.subset fun _ he ↦ he.1
      by_cases hB : B.Nonempty
      · obtain ⟨e, heG, he_not⟩ := hB
        obtain ⟨t₀, ht₀⟩ := h₀.edge_mem_iff.1 heG
        let τ₁ : Option ι₀ → Hypergraph α β
          | some t => (τ₀ t).deleteEdges {e}
          | none => edgeHypergraph G e
        obtain ⟨h₁, hw₁⟩ := attachLeaf_edge_isTreeDecomposition h₀ ht₀
        let B₁ : Set β :=
          {f ∈ G.edgeSet | ¬ ∃ t ∈ leafSet (attachLeaf T₀ t₀), τ₁ t = edgeHypergraph G f}
        have hB₁_sub : B₁ ⊆ B := by
          intro f ⟨hfG, hf_not⟩
          refine ⟨hfG, ?_⟩
          rintro ⟨t₁, ht₁_leaf, hτ₀_t₁⟩
          have ht₁_ne : t₁ ≠ t₀ := by
            rintro rfl
            have he_mem : e ∈ (edgeHypergraph G f).edgeSet := hτ₀_t₁ ▸ ht₀
            have hef : e = f := Set.mem_singleton_iff.1 he_mem
            subst hef
            exact he_not ⟨t₁, ht₁_leaf, hτ₀_t₁⟩
          have he_not_t₁ : e ∉ (τ₀ t₁).edgeSet :=
            fun he_t₁ ↦ ht₁_ne (h₀.eq_of_edge_mem ht₀ he_t₁).symm
          apply hf_not
          refine ⟨some t₁, (isLeaf_attachLeaf_some_iff ht₁_ne).2 ht₁_leaf, ?_⟩
          change (τ₀ t₁).deleteEdges {e} = edgeHypergraph G f
          rw [deleteEdges_singleton_eq_self he_not_t₁, hτ₀_t₁]
        have he_not_B₁ : e ∉ B₁ := by
          intro ⟨_, hnot⟩
          exact hnot ⟨none, isLeaf_attachLeaf_none T₀ t₀, rfl⟩
        have hlt : B₁.ncard < k := by
          rw [← hcard]
          exact Set.ncard_lt_ncard ⟨hB₁_sub, fun hsub ↦ he_not_B₁ (hsub ⟨heG, he_not⟩)⟩ hB_fin
        obtain ⟨ι', hfin', T', τ', h', hw', hclaim⟩ := ih B₁.ncard hlt (Option ι₀)
          (attachLeaf T₀ t₀) τ₁ h₁ rfl
        exact ⟨ι', hfin', T', τ', h', hw'.trans hw₁, hclaim⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hB
        refine ⟨ι₀, inferInstance, T₀, τ₀, h₀, le_rfl, ?_⟩
        intro e heG
        by_contra hnot
        have heB : e ∈ B := ⟨heG, hnot⟩
        rw [hB] at heB
        exact heB
  let eFin := Fintype.equivFin ι
  obtain ⟨ι', hfin', T', τ', h', hw', hclaim⟩ :=
    hmain _ (Fin (Fintype.card ι)) (T.map eFin.toEmbedding) (τ ∘ eFin.symm) (h.relabel eFin) rfl
  rw [treeDecompWidthPlusOne_comp_equiv] at hw'
  refine ⟨ι', hfin', T', τ', h', hw', hclaim, ?_⟩
  intro t ht_not_leaf
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he_t
  obtain ⟨t_e, ht_e_leaf, hτ'_te⟩ := hclaim e ((h'.le t).edgeSet_subset he_t)
  have he_te : e ∈ (τ' t_e).edgeSet := by
    rw [hτ'_te]
    exact Set.mem_singleton e
  have heq : t = t_e := h'.eq_of_edge_mem he_t he_te
  exact ht_not_leaf (heq ▸ ht_e_leaf)
def induceHom (T : SimpleGraph ι) (S : Set ι) : T.induce S →g T where
  toFun := Subtype.val
  map_rel' h := h
theorem degree_induce_le [Fintype ι] (T : SimpleGraph ι) (S : Set ι) [Fintype S]
    [DecidableRel (T.induce S).Adj] [DecidableRel T.Adj] (x : S) :
    (T.induce S).degree x ≤ T.degree x.1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have hsub : Subtype.val '' (T.induce S).neighborSet x ⊆ T.neighborSet x.1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)
theorem isLeaf_induce_of_isLeaf [Fintype ι] {T : SimpleGraph ι} {S : Set ι} [Fintype S]
    {x : S} (hx : IsLeaf T x.1) : IsLeaf (T.induce S) x := by
  classical
  exact (degree_induce_le T S x).trans hx
theorem isTree_induce_compl_singleton [Fintype ι] {T : SimpleGraph ι} (hT : T.IsTree)
    {t₀ : ι} [Fintype ({t₀}ᶜ : Set ι)]
    (hdeg1 : by classical exact T.degree t₀ = 1) :
    (T.induce {t₀}ᶜ).IsTree := by
  classical
  exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg1,
    hT.isAcyclic.comap (induceHom T {t₀}ᶜ) Subtype.val_injective⟩
theorem onTreePath_of_induce_compl_singleton {T : SimpleGraph ι} (hT : T.IsTree) {t₀ : ι}
    (hconn : (T.induce {t₀}ᶜ).Connected) {a b c : ({t₀}ᶜ : Set ι)}
    (hp : OnTreePath (T.induce {t₀}ᶜ) a b c) :
    OnTreePath T a.1 b.1 c.1 := by
  obtain ⟨q, hq⟩ := hconn.exists_isPath a b
  have hq_map : (q.map (induceHom T {t₀}ᶜ)).IsPath :=
    hq.map Subtype.val_injective
  change OnTreePath T (induceHom T {t₀}ᶜ a) (induceHom T {t₀}ᶜ b) (induceHom T {t₀}ᶜ c)
  rw [onTreePath_iff_of_isPath hT hq_map, Walk.support_map, List.mem_map]
  exact ⟨c, hp q hq, rfl⟩
theorem theorem_5_1_claim_2 [Fintype ι] {G : Hypergraph α β}
    (hno_iso : ∀ v ∈ G.vertexSet, ∃ e, G.Inc e v) (hE : G.edgeSet.Nonempty)
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    (hclaim1 : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T, τ t = edgeHypergraph G e) :
    ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ' : ι' → Hypergraph α β),
      IsTreeDecomposition G T' τ' ∧
      treeDecompWidthPlusOne τ' ≤ treeDecompWidthPlusOne τ ∧
      (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T', τ' t = edgeHypergraph G e) ∧
      (∀ t ∈ leafSet T', ∃ e ∈ G.edgeSet, τ' t = edgeHypergraph G e) ∧
      (∀ t ∉ leafSet T', (τ' t).edgeSet = ∅) := by
  classical
  have hmain : ∀ (n : ℕ) (ι₀ : Type) [Fintype ι₀] (T₀ : SimpleGraph ι₀)
      (τ₀ : ι₀ → Hypergraph α β),
      IsTreeDecomposition G T₀ τ₀ →
      (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T₀, τ₀ t = edgeHypergraph G e) →
      Fintype.card ι₀ = n →
      ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ' : ι' → Hypergraph α β),
        IsTreeDecomposition G T' τ' ∧
        treeDecompWidthPlusOne τ' ≤ treeDecompWidthPlusOne τ₀ ∧
        (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T', τ' t = edgeHypergraph G e) ∧
        (∀ t ∈ leafSet T', (τ' t).edgeSet.Nonempty) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ι₀ _ T₀ τ₀ h₀ hc1 hcard
      by_cases hbad : ∃ t₀ ∈ leafSet T₀, (τ₀ t₀).edgeSet = ∅
      · obtain ⟨t₀, ht₀_leaf, ht₀_empty⟩ := hbad
        obtain ⟨e₀, he₀⟩ := hE
        obtain ⟨t_e₀, _, hτ₀_te₀⟩ := hc1 e₀ he₀
        have ht₀_ne_te₀ : t₀ ≠ t_e₀ := by
          rintro rfl
          have hmem : e₀ ∈ (τ₀ t₀).edgeSet := by
            rw [hτ₀_te₀]
            exact Set.mem_singleton e₀
          rw [ht₀_empty] at hmem
          exact hmem
        have hdeg_pos : 1 ≤ T₀.degree t₀ := by
          obtain ⟨p, _⟩ := h₀.isTree.connected.exists_isPath t₀ t_e₀
          cases p with
          | nil => exact (ht₀_ne_te₀ rfl).elim
          | @cons _ w _ hadj _ =>
            rw [← card_neighborFinset_eq_degree]
            exact Finset.card_pos.2 ⟨w, (mem_neighborFinset T₀ t₀ w).2 hadj⟩
        have hdeg1 : T₀.degree t₀ = 1 := le_antisymm ht₀_leaf hdeg_pos
        let S : Set ι₀ := {t₀}ᶜ
        let T₁ := T₀.induce S
        let τ₁ : S → Hypergraph α β := fun x ↦ τ₀ x.1
        have hT₁_tree : T₁.IsTree := isTree_induce_compl_singleton h₀.isTree hdeg1
        have hc1' : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T₁, τ₁ t = edgeHypergraph G e := by
          intro e heG
          obtain ⟨t, ht_leaf, hτ_t⟩ := hc1 e heG
          have ht_ne : t ≠ t₀ := by
            rintro rfl
            have hmem : e ∈ (τ₀ t).edgeSet := by
              rw [hτ_t]
              exact Set.mem_singleton e
            rw [ht₀_empty] at hmem
            exact hmem
          exact ⟨⟨t, ht_ne⟩, isLeaf_induce_of_isLeaf ht_leaf, hτ_t⟩
        have h₁ : IsTreeDecomposition G T₁ τ₁ := by
          refine ⟨hT₁_tree, fun x ↦ h₀.le x.1, ?_, ?_, ?_⟩
          · apply Hypergraph.ext <;> ext x
            · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
              constructor
              · rintro ⟨a, hx⟩
                exact (h₀.le a.1).vertexSet_subset hx
              · intro hxG
                obtain ⟨e, hinc⟩ := hno_iso x hxG
                obtain ⟨t, _, hτ_t⟩ := hc1' e (G.edge_mem_of_inc hinc)
                refine ⟨t, ?_⟩
                rw [hτ_t]
                exact hinc
            · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
              constructor
              · rintro ⟨a, hx⟩
                exact (h₀.le a.1).edgeSet_subset hx
              · intro heG
                obtain ⟨t, _, hτ_t⟩ := hc1' x heG
                refine ⟨t, ?_⟩
                rw [hτ_t]
                exact Set.mem_singleton x
            · simp only [Hypergraph.biUnion, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨a, hinc⟩
                exact inc_of_le (h₀.le a.1) hinc
              · intro hincG
                obtain ⟨t, _, hτ_t⟩ := hc1' x (G.edge_mem_of_inc hincG)
                refine ⟨t, ?_⟩
                rw [hτ_t]
                exact ⟨rfl, hincG⟩
          · intro x y hne
            exact h₀.edgeSet_inter_eq (fun h ↦ hne (Subtype.ext h))
          · intro a c b hp
            exact h₀.inter_le (onTreePath_of_induce_compl_singleton h₀.isTree hT₁_tree.connected hp)
        have hw₁ : treeDecompWidthPlusOne τ₁ ≤ treeDecompWidthPlusOne τ₀ := by
          have : Nonempty S := h₁.nonempty
          rw [treeDecompWidthPlusOne_le_iff]
          intro x
          exact ncard_vertexSet_le_treeDecompWidthPlusOne τ₀ x.1
        have hlt : Fintype.card S < n := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx rfl)
        obtain ⟨ι', hfin', T', τ', h', hw', hc1'', hne'⟩ :=
          ih (Fintype.card S) hlt S T₁ τ₁ h₁ hc1' rfl
        exact ⟨ι', hfin', T', τ', h', hw'.trans hw₁, hc1'', hne'⟩
      · push Not at hbad
        exact ⟨ι₀, inferInstance, T₀, τ₀, h₀, le_rfl, hc1, hbad⟩
  let eFin := Fintype.equivFin ι
  have hc1_fin : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet (T.map eFin.toEmbedding),
      (τ ∘ eFin.symm) t = edgeHypergraph G e := by
    intro e heG
    obtain ⟨t, ht_leaf, hτ_t⟩ := hclaim1 e heG
    refine ⟨eFin t, (isLeaf_map eFin t).2 ht_leaf, ?_⟩
    simpa using hτ_t
  obtain ⟨ι', hfin', T', τ', h', hw', hc1', hne'⟩ :=
    hmain _ (Fin (Fintype.card ι)) (T.map eFin.toEmbedding) (τ ∘ eFin.symm)
      (h.relabel eFin) hc1_fin rfl
  rw [treeDecompWidthPlusOne_comp_equiv] at hw'
  have hnonleaf_empty : ∀ t ∉ leafSet T', (τ' t).edgeSet = ∅ := by
    intro t ht_not_leaf
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he_t
    obtain ⟨t_e, ht_e_leaf, hτ'_te⟩ := hc1' e ((h'.le t).edgeSet_subset he_t)
    have he_te : e ∈ (τ' t_e).edgeSet := by
      rw [hτ'_te]
      exact Set.mem_singleton e
    have heq : t = t_e := h'.eq_of_edge_mem he_t he_te
    exact ht_not_leaf (heq ▸ ht_e_leaf)
  have hleaf_eq : ∀ t ∈ leafSet T', ∃ e ∈ G.edgeSet, τ' t = edgeHypergraph G e := by
    intro t ht_leaf
    obtain ⟨e, he_t⟩ := hne' t ht_leaf
    have heG : e ∈ G.edgeSet := (h'.le t).edgeSet_subset he_t
    obtain ⟨t_e, _, hτ'_te⟩ := hc1' e heG
    have he_te : e ∈ (τ' t_e).edgeSet := by
      rw [hτ'_te]
      exact Set.mem_singleton e
    have heq : t = t_e := h'.eq_of_edge_mem he_t he_te
    exact ⟨e, heG, heq ▸ hτ'_te⟩
  exact ⟨ι', hfin', T', τ', h', hw', hc1', hleaf_eq, hnonleaf_empty⟩
def splitVertex (T : SimpleGraph ι) (t₀ w₁ w₂ : ι) : SimpleGraph (Option ι) where
  Adj a b :=
    match a, b with
    | some x, some y =>
        T.Adj x y ∧ ¬ (x = t₀ ∧ (y = w₁ ∨ y = w₂)) ∧ ¬ (y = t₀ ∧ (x = w₁ ∨ x = w₂))
    | some x, none => x = t₀ ∨ x = w₁ ∨ x = w₂
    | none, some y => y = t₀ ∨ y = w₁ ∨ y = w₂
    | none, none => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact T.loopless.irrefl x h.1⟩
theorem exists_walk_splitVertex {T : SimpleGraph ι} {t₀ w₁ w₂ : ι}
    {u v : ι} (p : T.Walk u v) :
    ∃ w : (splitVertex T t₀ w₁ w₂).Walk (some u) (some v),
      ∀ z ∈ w.support, projAttach t₀ z ∈ p.support := by
  induction p with
  | nil =>
    refine ⟨Walk.nil, fun z hz ↦ ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    simp [projAttach]
  | @cons a b c hadj q ih =>
    obtain ⟨wq, hwq⟩ := ih
    have hedge : ∃ we : (splitVertex T t₀ w₁ w₂).Walk (some a) (some b),
        ∀ z ∈ we.support, projAttach t₀ z = a ∨ projAttach t₀ z = b := by
      by_cases h1 : a = t₀ ∧ (b = w₁ ∨ b = w₂)
      · have ha : (splitVertex T t₀ w₁ w₂).Adj (some a) none := Or.inl h1.1
        have hb : (splitVertex T t₀ w₁ w₂).Adj none (some b) := Or.inr h1.2
        refine ⟨Walk.cons ha (Walk.cons hb Walk.nil), fun z hz ↦ ?_⟩
        rw [Walk.support_cons, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.mem_cons, List.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl h1.1.symm
        · exact Or.inr rfl
      · by_cases h2 : b = t₀ ∧ (a = w₁ ∨ a = w₂)
        · have ha : (splitVertex T t₀ w₁ w₂).Adj (some a) none := Or.inr h2.2
          have hb : (splitVertex T t₀ w₁ w₂).Adj none (some b) := Or.inl h2.1
          refine ⟨Walk.cons ha (Walk.cons hb Walk.nil), fun z hz ↦ ?_⟩
          rw [Walk.support_cons, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.mem_cons, List.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr h2.1.symm
          · exact Or.inr rfl
        · have hab : (splitVertex T t₀ w₁ w₂).Adj (some a) (some b) := ⟨hadj, h1, h2⟩
          refine ⟨Walk.cons hab Walk.nil, fun z hz ↦ ?_⟩
          rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
    obtain ⟨we, hwe⟩ := hedge
    refine ⟨we.append wq, fun z hz ↦ ?_⟩
    rcases (Walk.mem_support_append_iff _ _).1 hz with h1 | h2
    · rcases hwe z h1 with heq | heq
      · rw [heq]; exact List.mem_cons_self
      · rw [heq]; exact List.mem_cons_of_mem a q.start_mem_support
    · exact List.mem_cons_of_mem a (hwq z h2)
def toSomeWalkSplit (T : SimpleGraph ι) (t₀ w₁ w₂ : ι) :
    ∀ a : Option ι, (splitVertex T t₀ w₁ w₂).Walk a (some (projAttach t₀ a))
  | some _ => Walk.nil
  | none => Walk.cons (show (splitVertex T t₀ w₁ w₂).Adj none (some t₀) from Or.inl rfl) Walk.nil
theorem projAttach_mem_toSomeWalkSplit {T : SimpleGraph ι} {t₀ w₁ w₂ : ι} {a z : Option ι}
    (hz : z ∈ (toSomeWalkSplit T t₀ w₁ w₂ a).support) :
    projAttach t₀ z = projAttach t₀ a := by
  cases a with
  | none =>
    dsimp only [toSomeWalkSplit, projAttach] at hz ⊢
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rfl
  | some x =>
    dsimp only [toSomeWalkSplit, projAttach] at hz ⊢
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    rfl
theorem onTreePath_projAttach_of_splitVertex {T : SimpleGraph ι} {t₀ w₁ w₂ : ι}
    {a b c : Option ι} (h : OnTreePath (splitVertex T t₀ w₁ w₂) a b c) :
    OnTreePath T (projAttach t₀ a) (projAttach t₀ b) (projAttach t₀ c) := by
  intro p _
  obtain ⟨wp, hwp⟩ := exists_walk_splitVertex (t₀ := t₀) (w₁ := w₁) (w₂ := w₂) p
  let w : (splitVertex T t₀ w₁ w₂).Walk a b :=
    (toSomeWalkSplit T t₀ w₁ w₂ a).append
      (wp.append (toSomeWalkSplit T t₀ w₁ w₂ b).reverse)
  have hm : c ∈ w.support := mem_support_of_onTreePath h w
  rcases (Walk.mem_support_append_iff _ _).1 hm with h1 | h2
  · rw [projAttach_mem_toSomeWalkSplit h1]
    exact p.start_mem_support
  · rcases (Walk.mem_support_append_iff _ _).1 h2 with h3 | h4
    · exact hwp c h3
    · have h4' : c ∈ (toSomeWalkSplit T t₀ w₁ w₂ b).support.reverse :=
        Walk.support_reverse (toSomeWalkSplit T t₀ w₁ w₂ b) ▸ h4
      rw [projAttach_mem_toSomeWalkSplit (List.mem_reverse.1 h4')]
      exact p.end_mem_support
theorem degrees_splitVertex [Fintype ι] {T : SimpleGraph ι} {t₀ w₁ w₂ : ι}
    [DecidableRel (splitVertex T t₀ w₁ w₂).Adj] [DecidableRel T.Adj]
    (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂) :
    (splitVertex T t₀ w₁ w₂).degree none = 3 ∧
      (splitVertex T t₀ w₁ w₂).degree (some t₀) + 1 = T.degree t₀ ∧
      ∀ x : ι, x ≠ t₀ → (splitVertex T t₀ w₁ w₂).degree (some x) = T.degree x := by
  let T' := splitVertex T t₀ w₁ w₂
  have hne₁ : t₀ ≠ w₁ := hadj₁.ne
  have hne₂ : t₀ ≠ w₂ := hadj₂.ne
  refine ⟨?_, ?_, ?_⟩
  · rw [← ncard_neighborSet]
    have hset : T'.neighborSet none = {some t₀, some w₁, some w₂} := by
      ext z
      cases z <;> simp [T', splitVertex, mem_neighborSet]
    rw [hset, Set.ncard_insert_of_notMem, Set.ncard_pair (Option.some_injective ι |>.ne hw12)]
    simp [hne₁, hne₂]
  · rw [← ncard_neighborSet, ← ncard_neighborSet]
    let S₀ : Set ι := T.neighborSet t₀ \ {w₁, w₂}
    have hset : T'.neighborSet (some t₀) = insert none (Option.some '' S₀) := by
      ext z
      cases z with
      | none =>
        simp [T', splitVertex, mem_neighborSet]
      | some y =>
        simp [T', splitVertex, mem_neighborSet, S₀, hne₁, hne₂]
    have hnone_not : (none : Option ι) ∉ Option.some '' S₀ := by simp
    rw [hset, Set.ncard_insert_of_notMem hnone_not (Set.toFinite _),
      Set.ncard_image_of_injective _ (Option.some_injective ι)]
    have hsub : ({w₁, w₂} : Set ι) ⊆ T.neighborSet t₀ := by
      rintro y (rfl | rfl) <;> assumption
    have hdiff : S₀.ncard = (T.neighborSet t₀).ncard - ({w₁, w₂} : Set ι).ncard :=
      Set.ncard_sdiff hsub (Set.toFinite _)
    have hpair : ({w₁, w₂} : Set ι).ncard = 2 := Set.ncard_pair hw12
    have hge2 : 2 ≤ (T.neighborSet t₀).ncard := by
      rw [← hpair]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · intro x hxt₀
    rw [← ncard_neighborSet, ← ncard_neighborSet]
    have hbij : Set.BijOn (projAttach t₀) (T'.neighborSet (some x)) (T.neighborSet x) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro (_ | y) hz
        · simp only [T', splitVertex, mem_neighborSet] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hxt₀ rfl).elim
          · exact hadj₁.symm
          · exact hadj₂.symm
        · exact hz.1
      · rintro (_ | y₁) hz₁ (_ | y₂) hz₂ heq
        · rfl
        · change t₀ = y₂ at heq
          subst heq
          rcases hz₁ with rfl | hxw₁ | hxw₂
          · exact (hxt₀ rfl).elim
          · exact (hz₂.2.2 ⟨rfl, Or.inl hxw₁⟩).elim
          · exact (hz₂.2.2 ⟨rfl, Or.inr hxw₂⟩).elim
        · change y₁ = t₀ at heq
          subst heq
          rcases hz₂ with rfl | hxw₁ | hxw₂
          · exact (hxt₀ rfl).elim
          · exact (hz₁.2.2 ⟨rfl, Or.inl hxw₁⟩).elim
          · exact (hz₁.2.2 ⟨rfl, Or.inr hxw₂⟩).elim
        · exact congrArg Option.some heq
      · intro y hy
        by_cases hcase : y = t₀ ∧ (x = w₁ ∨ x = w₂)
        · exact ⟨none, Or.inr hcase.2, hcase.1.symm⟩
        · refine ⟨some y, ?_, rfl⟩
          change T.Adj x y ∧ ¬ (x = t₀ ∧ (y = w₁ ∨ y = w₂)) ∧ ¬ (y = t₀ ∧ (x = w₁ ∨ x = w₂))
          refine ⟨hy, ?_, hcase⟩
          rintro ⟨rfl, _⟩
          exact hxt₀ rfl
    rw [← hbij.image_eq, hbij.injOn.ncard_image]
theorem mem_leafSet_splitVertex_iff [Fintype ι] {T : SimpleGraph ι} {t₀ w₁ w₂ : ι}
    [DecidableRel T.Adj]
    (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂)
    (ht₀_deg : 4 ≤ T.degree t₀) (a : Option ι) :
    a ∈ leafSet (splitVertex T t₀ w₁ w₂) ↔ ∃ x ∈ leafSet T, a = some x := by
  classical
  obtain ⟨hdeg_none, hdeg_t₀, hdeg_other⟩ := degrees_splitVertex hadj₁ hadj₂ hw12
  have hleaf_T : ∀ x : ι, x ∈ leafSet T ↔ T.degree x ≤ 1 := by
    intro x
    unfold leafSet IsLeaf
    rw [Set.mem_ofPred_eq]
    convert Iff.rfl
  have hleaf_T' : ∀ z : Option ι,
      z ∈ leafSet (splitVertex T t₀ w₁ w₂) ↔ (splitVertex T t₀ w₁ w₂).degree z ≤ 1 := by
    intro z
    unfold leafSet IsLeaf
    rw [Set.mem_ofPred_eq]
  have ht₀_not_leaf : t₀ ∉ leafSet T := by
    rw [hleaf_T]
    omega
  cases a with
  | none =>
    rw [hleaf_T']
    constructor
    · intro hnone
      omega
    · rintro ⟨_, _, h⟩
      exact nomatch h
  | some x =>
    rw [hleaf_T']
    by_cases hxt₀ : x = t₀
    · subst hxt₀
      constructor
      · intro hsome
        omega
      · rintro ⟨y, hy, heq⟩
        exact (ht₀_not_leaf (Option.some.inj heq ▸ hy)).elim
    · constructor
      · intro hx
        refine ⟨x, ?_, rfl⟩
        rw [hleaf_T, ← hdeg_other x hxt₀]
        exact hx
      · rintro ⟨y, hy, heq⟩
        cases Option.some.inj heq
        rw [hleaf_T] at hy
        rwa [hdeg_other x hxt₀]
theorem sum_degree_sub_three_splitVertex_lt [Fintype ι] {T : SimpleGraph ι} {t₀ w₁ w₂ : ι}
    [DecidableRel (splitVertex T t₀ w₁ w₂).Adj] [DecidableRel T.Adj]
    (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂)
    (ht₀_deg : 4 ≤ T.degree t₀) :
    (∑ a : Option ι, ((splitVertex T t₀ w₁ w₂).degree a - 3)) <
      ∑ x : ι, (T.degree x - 3) := by
  classical
  let T' := splitVertex T t₀ w₁ w₂
  obtain ⟨hdeg_none, hdeg_t₀, hdeg_other⟩ := degrees_splitVertex hadj₁ hadj₂ hw12
  have hs1 : ∑ x : ι, (T'.degree (some x) - 3) =
      (T'.degree (some t₀) - 3) + ∑ x ∈ Finset.univ.erase t₀, (T'.degree (some x) - 3) :=
    (Finset.add_sum_erase (Finset.univ : Finset ι)
      (fun x ↦ T'.degree (some x) - 3) (Finset.mem_univ t₀)).symm
  have hs2 : ∑ x : ι, (T.degree x - 3) =
      (T.degree t₀ - 3) + ∑ x ∈ Finset.univ.erase t₀, (T.degree x - 3) :=
    (Finset.add_sum_erase (Finset.univ : Finset ι)
      (fun x ↦ T.degree x - 3) (Finset.mem_univ t₀)).symm
  have heq_rest : ∑ x ∈ Finset.univ.erase t₀, (T'.degree (some x) - 3) =
      ∑ x ∈ Finset.univ.erase t₀, (T.degree x - 3) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hdeg_other x (Finset.ne_of_mem_erase hx)]
  have hdeg_t₀' : T'.degree (some t₀) + 1 = T.degree t₀ := hdeg_t₀
  rw [Fintype.sum_option, hdeg_none, hs1, hs2, heq_rest]
  omega
theorem isTree_splitVertex [Fintype ι] {T : SimpleGraph ι} (hT : T.IsTree) {t₀ w₁ w₂ : ι}
    (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂) :
    (splitVertex T t₀ w₁ w₂).IsTree := by
  classical
  let T' := splitVertex T t₀ w₁ w₂
  have hconn : T'.Connected := by
    refine Connected.mk fun a b ↦ ?_
    obtain ⟨p⟩ := hT.connected (projAttach t₀ a) (projAttach t₀ b)
    obtain ⟨wp, _⟩ := exists_walk_splitVertex (t₀ := t₀) (w₁ := w₁) (w₂ := w₂) p
    exact ⟨(toSomeWalkSplit T t₀ w₁ w₂ a).append
      (wp.append (toSomeWalkSplit T t₀ w₁ w₂ b).reverse)⟩
  obtain ⟨hdeg_none, hdeg_t₀, hdeg_other⟩ := degrees_splitVertex hadj₁ hadj₂ hw12
  have hsum_some : ∑ x : ι, T'.degree (some x) + 1 = ∑ x : ι, T.degree x := by
    have h1 : ∑ x : ι, T'.degree (some x) =
        T'.degree (some t₀) + ∑ x ∈ Finset.univ.erase t₀, T'.degree (some x) :=
      (Finset.add_sum_erase (Finset.univ : Finset ι) (fun x ↦ T'.degree (some x))
        (Finset.mem_univ t₀)).symm
    have h2 : ∑ x : ι, T.degree x =
        T.degree t₀ + ∑ x ∈ Finset.univ.erase t₀, T.degree x :=
      (Finset.add_sum_erase (Finset.univ : Finset ι) (fun x ↦ T.degree x)
        (Finset.mem_univ t₀)).symm
    have heq_rest : ∑ x ∈ Finset.univ.erase t₀, T'.degree (some x) =
        ∑ x ∈ Finset.univ.erase t₀, T.degree x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact hdeg_other x (Finset.ne_of_mem_erase hx)
    have hdeg_t₀' : T'.degree (some t₀) + 1 = T.degree t₀ := hdeg_t₀
    rw [h1, h2, heq_rest]
    omega
  have hsum_all : ∑ z : Option ι, T'.degree z = (∑ x : ι, T.degree x) + 2 := by
    rw [Fintype.sum_option, hdeg_none]
    omega
  have htwice' := T'.sum_degrees_eq_twice_card_edges
  have htwice := T.sum_degrees_eq_twice_card_edges
  have hedge : Nat.card T'.edgeSet = Nat.card T.edgeSet + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← T'.edgeFinset_card,
      ← T.edgeFinset_card]
    omega
  have hcardT : Nat.card T.edgeSet + 1 = Nat.card ι :=
    (isTree_iff_connected_and_card.1 hT).2
  refine isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩
  rw [hedge, hcardT, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
theorem splitVertex_isTreeDecomposition [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    {t₀ w₁ w₂ : ι} (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂)
    (ht₀_empty : (τ t₀).edgeSet = ∅) :
    IsTreeDecomposition G (splitVertex T t₀ w₁ w₂) (fun a ↦ τ (projAttach t₀ a)) ∧
      treeDecompWidthPlusOne (fun a ↦ τ (projAttach t₀ a)) ≤ treeDecompWidthPlusOne τ := by
  refine ⟨⟨isTree_splitVertex h.isTree hadj₁ hadj₂ hw12, fun a ↦ h.le (projAttach t₀ a),
    ?_, ?_, ?_⟩, ?_⟩
  · apply Hypergraph.ext <;> ext x
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨a, hx⟩
        exact (h.le (projAttach t₀ a)).vertexSet_subset hx
      · intro hxG
        obtain ⟨t, ht⟩ := h.vertex_mem_iff.1 hxG
        exact ⟨some t, ht⟩
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨a, hx⟩
        exact (h.le (projAttach t₀ a)).edgeSet_subset hx
      · intro heG
        obtain ⟨t, ht⟩ := h.edge_mem_iff.1 heG
        exact ⟨some t, ht⟩
    · simp only [Hypergraph.biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, hinc⟩
        exact inc_of_le (h.le (projAttach t₀ a)) hinc
      · intro hincG
        obtain ⟨t, ht⟩ := h.inc_iff.1 hincG
        exact ⟨some t, ht⟩
  · intro a b hne
    by_cases hproj : projAttach t₀ a = projAttach t₀ b
    · have ha : projAttach t₀ a = t₀ := by
        cases a <;> cases b
        · exact (hne rfl).elim
        · exact rfl
        · exact hproj
        · exact (hne (congrArg Option.some hproj)).elim
      change (τ (projAttach t₀ a)).edgeSet ∩ (τ (projAttach t₀ b)).edgeSet = ∅
      rw [← hproj, ha, ht₀_empty, Set.inter_self]
    · exact h.edgeSet_inter_eq hproj
  · intro a c b hp
    exact h.inter_le (onTreePath_projAttach_of_splitVertex hp)
  · rw [treeDecompWidthPlusOne_le_iff]
    intro a
    exact ncard_vertexSet_le_treeDecompWidthPlusOne τ (projAttach t₀ a)
theorem theorem_5_1_claim_3 [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    (hc1 : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T, τ t = edgeHypergraph G e)
    (hc2 : ∀ t ∈ leafSet T, ∃ e ∈ G.edgeSet, τ t = edgeHypergraph G e)
    (hnonleaf : ∀ t ∉ leafSet T, (τ t).edgeSet = ∅) :
    ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ' : ι' → Hypergraph α β),
      IsTreeDecomposition G T' τ' ∧
      treeDecompWidthPlusOne τ' ≤ treeDecompWidthPlusOne τ ∧
      (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T', τ' t = edgeHypergraph G e) ∧
      (∀ t ∈ leafSet T', ∃ e ∈ G.edgeSet, τ' t = edgeHypergraph G e) ∧
      (∀ t ∉ leafSet T', (τ' t).edgeSet = ∅) ∧
      (∀ t : ι', by classical exact T'.degree t ≤ 3) := by
  classical
  have hmain : ∀ (m : ℕ) (ι₀ : Type) [Fintype ι₀] (T₀ : SimpleGraph ι₀)
      (τ₀ : ι₀ → Hypergraph α β),
      IsTreeDecomposition G T₀ τ₀ →
      (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T₀, τ₀ t = edgeHypergraph G e) →
      (∀ t ∈ leafSet T₀, ∃ e ∈ G.edgeSet, τ₀ t = edgeHypergraph G e) →
      (∀ t ∉ leafSet T₀, (τ₀ t).edgeSet = ∅) →
      (∑ x : ι₀, (T₀.degree x - 3)) = m →
      ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ' : ι' → Hypergraph α β),
        IsTreeDecomposition G T' τ' ∧
        treeDecompWidthPlusOne τ' ≤ treeDecompWidthPlusOne τ₀ ∧
        (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T', τ' t = edgeHypergraph G e) ∧
        (∀ t ∈ leafSet T', ∃ e ∈ G.edgeSet, τ' t = edgeHypergraph G e) ∧
        (∀ t ∉ leafSet T', (τ' t).edgeSet = ∅) ∧
        (∀ t : ι', T'.degree t ≤ 3) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro ι₀ _ T₀ τ₀ h₀ h1 h2 hnl hsum
      by_cases hex : ∃ t₀ : ι₀, 4 ≤ T₀.degree t₀
      · obtain ⟨t₀, ht₀_deg⟩ := hex
        have hcard_ge2 : 1 < (T₀.neighborFinset t₀).card := by
          rw [card_neighborFinset_eq_degree]
          omega
        obtain ⟨w₁, w₂, hw₁, hw₂, hw12⟩ := Finset.one_lt_card_iff.1 hcard_ge2
        have hadj₁ : T₀.Adj t₀ w₁ := (mem_neighborFinset T₀ t₀ w₁).1 hw₁
        have hadj₂ : T₀.Adj t₀ w₂ := (mem_neighborFinset T₀ t₀ w₂).1 hw₂
        have ht₀_not_leaf : t₀ ∉ leafSet T₀ := by
          intro hleaf
          change T₀.degree t₀ ≤ 1 at hleaf
          omega
        obtain ⟨h₁, hw₁_le⟩ :=
          splitVertex_isTreeDecomposition h₀ hadj₁ hadj₂ hw12 (hnl t₀ ht₀_not_leaf)
        let T₁ := splitVertex T₀ t₀ w₁ w₂
        let τ₁ : Option ι₀ → Hypergraph α β := fun a ↦ τ₀ (projAttach t₀ a)
        have hleaf_iff := mem_leafSet_splitVertex_iff hadj₁ hadj₂ hw12 ht₀_deg
        have h1' : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T₁, τ₁ t = edgeHypergraph G e := by
          intro e heG
          obtain ⟨x, hx_leaf, hτ_x⟩ := h1 e heG
          exact ⟨some x, (hleaf_iff (some x)).2 ⟨x, hx_leaf, rfl⟩, hτ_x⟩
        have h2' : ∀ a ∈ leafSet T₁, ∃ e ∈ G.edgeSet, τ₁ a = edgeHypergraph G e := by
          intro a ha_leaf
          obtain ⟨x, hx_leaf, rfl⟩ := (hleaf_iff a).1 ha_leaf
          exact h2 x hx_leaf
        have hnl' : ∀ a ∉ leafSet T₁, (τ₁ a).edgeSet = ∅ := by
          rintro (_ | x) ha_not
          · exact hnl t₀ ht₀_not_leaf
          · exact hnl x (fun hx ↦ ha_not ((hleaf_iff (some x)).2 ⟨x, hx, rfl⟩))
        have hlt : (∑ a : Option ι₀, (T₁.degree a - 3)) < m := by
          rw [← hsum]
          exact sum_degree_sub_three_splitVertex_lt hadj₁ hadj₂ hw12 ht₀_deg
        obtain ⟨ι', hfin', T', τ', h', hw', hc1', hc2', hnl'', hdeg'⟩ :=
          ih (∑ a : Option ι₀, (T₁.degree a - 3)) hlt (Option ι₀) T₁ τ₁ h₁ h1' h2' hnl' rfl
        exact ⟨ι', hfin', T', τ', h', hw'.trans hw₁_le, hc1', hc2', hnl'', hdeg'⟩
      · push Not at hex
        exact ⟨ι₀, inferInstance, T₀, τ₀, h₀, le_rfl, h1, h2, hnl, fun t ↦ by have := hex t; omega⟩
  let eFin := Fintype.equivFin ι
  have hc1_fin : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet (T.map eFin.toEmbedding),
      (τ ∘ eFin.symm) t = edgeHypergraph G e := by
    intro e heG
    obtain ⟨t, ht_leaf, hτ_t⟩ := hc1 e heG
    refine ⟨eFin t, (isLeaf_map eFin t).2 ht_leaf, ?_⟩
    simpa using hτ_t
  have hc2_fin : ∀ t ∈ leafSet (T.map eFin.toEmbedding),
      ∃ e ∈ G.edgeSet, (τ ∘ eFin.symm) t = edgeHypergraph G e := by
    intro t ht_leaf
    obtain ⟨x, rfl⟩ := eFin.surjective t
    rw [leafSet, Set.mem_ofPred_eq, isLeaf_map] at ht_leaf
    simpa using hc2 x ht_leaf
  have hnl_fin : ∀ t ∉ leafSet (T.map eFin.toEmbedding),
      ((τ ∘ eFin.symm) t).edgeSet = ∅ := by
    intro t ht_not
    obtain ⟨x, rfl⟩ := eFin.surjective t
    rw [leafSet, Set.mem_ofPred_eq, isLeaf_map] at ht_not
    simpa using hnonleaf x ht_not
  obtain ⟨ι', hfin', T', τ', h', hw', hc1', hc2', hnl', hdeg'⟩ :=
    hmain _ (Fin (Fintype.card ι)) (T.map eFin.toEmbedding) (τ ∘ eFin.symm)
      (h.relabel eFin) hc1_fin hc2_fin hnl_fin rfl
  rw [treeDecompWidthPlusOne_comp_equiv] at hw'
  refine ⟨ι', hfin', T', τ', h', hw', hc1', hc2', hnl', fun t ↦ ?_⟩
  convert hdeg' t
end GraphMinor.GM10
end
section
namespace GraphMinor.GM10
open SimpleGraph Hypergraph
variable {α β ι : Type}
def suppressVertex (T : SimpleGraph ι) (t₀ w₁ w₂ : ι) : SimpleGraph ({t₀}ᶜ : Set ι) where
  Adj a b := a.1 ≠ b.1 ∧ (T.Adj a.1 b.1 ∨ (a.1 = w₁ ∧ b.1 = w₂) ∨ (a.1 = w₂ ∧ b.1 = w₁))
  symm := ⟨by
    rintro a b ⟨hne, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨h2, h1⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem not_adj_of_common_neighbor_in_tree {T : SimpleGraph ι} (hT : T.IsTree)
    {t₀ w₁ w₂ : ι} (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂) :
    ¬ T.Adj w₁ w₂ := by
  intro hadj12
  have hp1 : (Walk.cons hadj12 Walk.nil).IsPath := by
    rw [Walk.isPath_def]
    simp [hadj12.ne]
  have hp2 : (Walk.cons hadj₁.symm (Walk.cons hadj₂ Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp [hadj₁.ne.symm, hw12, hadj₂.ne]
  have heq : (⟨Walk.cons hadj12 Walk.nil, hp1⟩ : T.Path w₁ w₂) =
      ⟨Walk.cons hadj₁.symm (Walk.cons hadj₂ Walk.nil), hp2⟩ :=
    @Subsingleton.elim _ (hT.isAcyclic.subsingleton_path w₁ w₂) _ _
  have hlen := congrArg (fun p : T.Path w₁ w₂ ↦ p.1.length) heq
  simp at hlen
theorem exists_walk_suppressVertex {T : SimpleGraph ι} {t₀ w₁ w₂ : ι}
    (hadj_iff : ∀ y, T.Adj t₀ y ↔ y = w₁ ∨ y = w₂)
    {u v : ι} (p : T.Walk u v) :
    ∀ (hu : u ≠ t₀) (hv : v ≠ t₀),
      ∃ w : (suppressVertex T t₀ w₁ w₂).Walk ⟨u, hu⟩ ⟨v, hv⟩,
        ∀ z ∈ w.support, z.1 ∈ p.support := by
  suffices ∀ (n : ℕ) {u v : ι} (p : T.Walk u v), p.length = n →
      ∀ (hu : u ≠ t₀) (hv : v ≠ t₀),
        ∃ w : (suppressVertex T t₀ w₁ w₂).Walk ⟨u, hu⟩ ⟨v, hv⟩,
          ∀ z ∈ w.support, z.1 ∈ p.support from
    this p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v p hlen hu hv
    cases p with
    | nil =>
      refine ⟨Walk.nil, fun z hz ↦ ?_⟩
      rw [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact List.mem_singleton.2 rfl
    | @cons _ b c hadj q =>
      by_cases hb : b = t₀
      · subst hb
        cases q with
        | nil => exact (hv rfl).elim
        | @cons _ d _ hadj2 q' =>
          have hlt : q'.length < n := by
            rw [← hlen]
            simp
          by_cases had : u = d
          · subst had
            obtain ⟨wq', hwq'⟩ := ih q'.length hlt q' rfl hu hv
            refine ⟨wq', fun z hz ↦ ?_⟩
            exact List.mem_cons_of_mem u (List.mem_cons_of_mem b (hwq' z hz))
          · have hd_ne : d ≠ b := hadj2.ne.symm
            obtain ⟨wq', hwq'⟩ := ih q'.length hlt q' rfl hd_ne hv
            have ha_w : u = w₁ ∨ u = w₂ := (hadj_iff u).1 hadj.symm
            have hd_w : d = w₁ ∨ d = w₂ := (hadj_iff d).1 hadj2
            have hadj_supp : (suppressVertex T b w₁ w₂).Adj ⟨u, hu⟩ ⟨d, hd_ne⟩ := by
              refine ⟨had, Or.inr ?_⟩
              rcases ha_w with rfl | rfl <;> rcases hd_w with rfl | rfl
              · exact (had rfl).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact (had rfl).elim
            refine ⟨Walk.cons hadj_supp wq', fun z hz ↦ ?_⟩
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem u (List.mem_cons_of_mem b (hwq' z hz))
      · have hlt : q.length < n := by
          rw [← hlen]
          simp
        obtain ⟨wq, hwq⟩ := ih q.length hlt q rfl hb hv
        have hadj_supp : (suppressVertex T t₀ w₁ w₂).Adj ⟨u, hu⟩ ⟨b, hb⟩ :=
          ⟨hadj.ne, Or.inl hadj⟩
        refine ⟨Walk.cons hadj_supp wq, fun z hz ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem u (hwq z hz)
theorem onTreePath_of_suppressVertex {T : SimpleGraph ι} {t₀ w₁ w₂ : ι}
    (hadj_iff : ∀ y, T.Adj t₀ y ↔ y = w₁ ∨ y = w₂)
    {a b c : ({t₀}ᶜ : Set ι)} (hp : OnTreePath (suppressVertex T t₀ w₁ w₂) a b c) :
    OnTreePath T a.1 b.1 c.1 := by
  intro p _
  obtain ⟨w, hw⟩ := exists_walk_suppressVertex hadj_iff p a.2 b.2
  exact hw c (mem_support_of_onTreePath hp w)
theorem degree_suppressVertex [Fintype ι] {T : SimpleGraph ι} (hT : T.IsTree) {t₀ w₁ w₂ : ι}
    [Fintype ({t₀}ᶜ : Set ι)]
    [DecidableRel (suppressVertex T t₀ w₁ w₂).Adj] [DecidableRel T.Adj]
    (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂)
    (hadj_iff : ∀ y, T.Adj t₀ y ↔ y = w₁ ∨ y = w₂) (x : ({t₀}ᶜ : Set ι)) :
    (suppressVertex T t₀ w₁ w₂).degree x = T.degree x.1 := by
  classical
  let T' := suppressVertex T t₀ w₁ w₂
  have hnot_adj12 : ¬ T.Adj w₁ w₂ := not_adj_of_common_neighbor_in_tree hT hadj₁ hadj₂ hw12
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  let g : ({t₀}ᶜ : Set ι) → ι := fun y ↦ if T.Adj x.1 y.1 then y.1 else t₀
  have hbij : Set.BijOn g (T'.neighborSet x) (T.neighborSet x.1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      dsimp only [g]
      split_ifs with hxy
      · exact hxy
      · rcases hy.2 with hxy' | ⟨hx1, _⟩ | ⟨hx2, _⟩
        · exact (hxy hxy').elim
        · rw [hx1]; exact hadj₁.symm
        · rw [hx2]; exact hadj₂.symm
    · intro y₁ hy₁ y₂ hy₂ heq
      dsimp only [g] at heq
      split_ifs at heq with h1 h2 h2
      · exact Subtype.ext heq
      · exact (y₁.2 heq).elim
      · exact (y₂.2 heq.symm).elim
      · rcases hy₁.2 with h1' | ⟨hxw₁, hy₁w₂⟩ | ⟨hxw₂, hy₁w₁⟩
        · exact (h1 h1').elim
        · rcases hy₂.2 with h2' | ⟨_, hy₂w₂⟩ | ⟨hxw₂, _⟩
          · exact (h2 h2').elim
          · exact Subtype.ext (hy₁w₂.trans hy₂w₂.symm)
          · exact (hw12 (hxw₁.symm.trans hxw₂)).elim
        · rcases hy₂.2 with h2' | ⟨hxw₁, _⟩ | ⟨_, hy₂w₁⟩
          · exact (h2 h2').elim
          · exact (hw12 (hxw₁.symm.trans hxw₂)).elim
          · exact Subtype.ext (hy₁w₁.trans hy₂w₁.symm)
    · intro z hz
      have hxz : T.Adj x.1 z := hz
      by_cases hzt₀ : z = t₀
      · subst hzt₀
        rcases (hadj_iff x.1).1 hxz.symm with hxw₁ | hxw₂
        · refine ⟨⟨w₂, hadj₂.ne.symm⟩, ⟨by change x.1 ≠ w₂; rw [hxw₁]; exact hw12,
            Or.inr (Or.inl ⟨hxw₁, rfl⟩)⟩, ?_⟩
          dsimp only [g]
          have hnot : ¬ T.Adj x.1 w₂ := by rwa [hxw₁]
          exact ite_eq_right_iff.2 fun h ↦ (hnot h).elim
        · refine ⟨⟨w₁, hadj₁.ne.symm⟩, ⟨by change x.1 ≠ w₁; rw [hxw₂]; exact hw12.symm,
            Or.inr (Or.inr ⟨hxw₂, rfl⟩)⟩, ?_⟩
          dsimp only [g]
          have hnot : ¬ T.Adj x.1 w₁ := by
            rw [hxw₂]
            exact fun h ↦ hnot_adj12 h.symm
          exact ite_eq_right_iff.2 fun h ↦ (hnot h).elim
      · refine ⟨⟨z, hzt₀⟩, ⟨hxz.ne, Or.inl hxz⟩, ?_⟩
        dsimp only [g]
        exact ite_eq_left_iff.2 fun h ↦ (h hxz).elim
  rw [← hbij.image_eq, hbij.injOn.ncard_image]
theorem isTree_suppressVertex [Fintype ι] {T : SimpleGraph ι} (hT : T.IsTree) {t₀ w₁ w₂ : ι}
    [Fintype ({t₀}ᶜ : Set ι)]
    (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂)
    (hadj_iff : ∀ y, T.Adj t₀ y ↔ y = w₁ ∨ y = w₂) :
    (suppressVertex T t₀ w₁ w₂).IsTree := by
  classical
  let T' := suppressVertex T t₀ w₁ w₂
  have hconn : T'.Connected := by
    have : Nonempty ({t₀}ᶜ : Set ι) := ⟨⟨w₁, hadj₁.ne.symm⟩⟩
    refine Connected.mk fun a b ↦ ?_
    obtain ⟨p⟩ := hT.connected a.1 b.1
    obtain ⟨w, _⟩ := exists_walk_suppressVertex hadj_iff p a.2 b.2
    exact ⟨w⟩
  have hdeg_t₀ : T.degree t₀ = 2 := by
    rw [← ncard_neighborSet]
    have hset : T.neighborSet t₀ = {w₁, w₂} := by
      ext y
      exact hadj_iff y
    rw [hset, Set.ncard_pair hw12]
  have hsum_compl : ∑ x : ({t₀}ᶜ : Set ι), T'.degree x =
      ∑ x ∈ Finset.univ.erase t₀, T.degree x := by
    have h1 : ∑ x : ({t₀}ᶜ : Set ι), T'.degree x =
        ∑ x : ({t₀}ᶜ : Set ι), T.degree x.1 :=
      Finset.sum_congr rfl fun x _ ↦ degree_suppressVertex hT hadj₁ hadj₂ hw12 hadj_iff x
    rw [h1]
    refine Finset.sum_bij (fun (x : ({t₀}ᶜ : Set ι)) _ ↦ x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.2 ⟨x.2, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro y hy
      exact ⟨⟨y, (Finset.mem_erase.1 hy).1⟩, Finset.mem_univ _, rfl⟩
    · intros
      rfl
  have hsum_all : ∑ x : ι, T.degree x =
      T.degree t₀ + ∑ x ∈ Finset.univ.erase t₀, T.degree x :=
    (Finset.add_sum_erase (Finset.univ : Finset ι) (fun x ↦ T.degree x)
      (Finset.mem_univ t₀)).symm
  have htwice' := T'.sum_degrees_eq_twice_card_edges
  have htwice := T.sum_degrees_eq_twice_card_edges
  have hedge : Nat.card T'.edgeSet + 1 = Nat.card T.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← T'.edgeFinset_card,
      ← T.edgeFinset_card]
    omega
  have hcardT : Nat.card T.edgeSet + 1 = Nat.card ι :=
    (isTree_iff_connected_and_card.1 hT).2
  have hcard_compl : Nat.card ({t₀}ᶜ : Set ι) + 1 = Nat.card ι := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.erase t₀) (fun x ↦ by simp [Finset.mem_erase]),
      Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ]
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨t₀⟩
    omega
  refine isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩
  have hgoal : Nat.card T'.edgeSet + 1 = Nat.card ({t₀}ᶜ : Set ι) := by
    omega
  exact hgoal
theorem suppressVertex_isTreeDecomposition [Fintype ι] {G : Hypergraph α β}
    (hno_iso : ∀ v ∈ G.vertexSet, ∃ e, G.Inc e v)
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    {t₀ w₁ w₂ : ι} [Fintype ({t₀}ᶜ : Set ι)]
    (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂)
    (hadj_iff : ∀ y, T.Adj t₀ y ↔ y = w₁ ∨ y = w₂)
    (hc1 : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T, τ t = edgeHypergraph G e) :
    IsTreeDecomposition G (suppressVertex T t₀ w₁ w₂) (fun x ↦ τ x.1) ∧
      treeDecompWidthPlusOne (fun (x : ({t₀}ᶜ : Set ι)) ↦ τ x.1) ≤ treeDecompWidthPlusOne τ := by
  have ht₀_not_leaf : t₀ ∉ leafSet T := by
    classical
    unfold leafSet IsLeaf
    rw [Set.mem_ofPred_eq, ← ncard_neighborSet]
    have hset : T.neighborSet t₀ = {w₁, w₂} := by ext y; exact hadj_iff y
    rw [hset, Set.ncard_pair hw12]
    omega
  have hc1' : ∀ e ∈ G.edgeSet, ∃ x : ({t₀}ᶜ : Set ι), τ x.1 = edgeHypergraph G e := by
    intro e heG
    obtain ⟨t, ht_leaf, hτ_t⟩ := hc1 e heG
    have ht_ne : t ≠ t₀ := fun h ↦ ht₀_not_leaf (h ▸ ht_leaf)
    exact ⟨⟨t, ht_ne⟩, hτ_t⟩
  have hT' : (suppressVertex T t₀ w₁ w₂).IsTree :=
    isTree_suppressVertex h.isTree hadj₁ hadj₂ hw12 hadj_iff
  have : Nonempty ({t₀}ᶜ : Set ι) := hT'.connected.nonempty
  refine ⟨⟨hT', fun x ↦ h.le x.1, ?_, ?_, ?_⟩, ?_⟩
  · apply Hypergraph.ext <;> ext x
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨a, hx⟩
        exact (h.le a.1).vertexSet_subset hx
      · intro hxG
        obtain ⟨e, hinc⟩ := hno_iso x hxG
        obtain ⟨a, hτ_a⟩ := hc1' e (G.edge_mem_of_inc hinc)
        refine ⟨a, ?_⟩
        rw [hτ_a]
        exact hinc
    · simp only [Hypergraph.biUnion, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨a, hx⟩
        exact (h.le a.1).edgeSet_subset hx
      · intro heG
        obtain ⟨a, hτ_a⟩ := hc1' x heG
        refine ⟨a, ?_⟩
        rw [hτ_a]
        exact Set.mem_singleton x
    · simp only [Hypergraph.biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, hinc⟩
        exact inc_of_le (h.le a.1) hinc
      · intro hincG
        obtain ⟨a, hτ_a⟩ := hc1' x (G.edge_mem_of_inc hincG)
        refine ⟨a, ?_⟩
        rw [hτ_a]
        exact ⟨rfl, hincG⟩
  · intro x y hne
    exact h.edgeSet_inter_eq (fun heq ↦ hne (Subtype.ext heq))
  · intro a c b hp
    exact h.inter_le (onTreePath_of_suppressVertex hadj_iff hp)
  · rw [treeDecompWidthPlusOne_le_iff]
    intro x
    exact ncard_vertexSet_le_treeDecompWidthPlusOne τ x.1
theorem mem_leafSet_suppressVertex_iff [Fintype ι] {T : SimpleGraph ι} (hT : T.IsTree)
    {t₀ w₁ w₂ : ι} [Fintype ({t₀}ᶜ : Set ι)]
    (hadj₁ : T.Adj t₀ w₁) (hadj₂ : T.Adj t₀ w₂) (hw12 : w₁ ≠ w₂)
    (hadj_iff : ∀ y, T.Adj t₀ y ↔ y = w₁ ∨ y = w₂) (x : ({t₀}ᶜ : Set ι)) :
    x ∈ leafSet (suppressVertex T t₀ w₁ w₂) ↔ x.1 ∈ leafSet T := by
  classical
  unfold leafSet IsLeaf
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    degree_suppressVertex hT hadj₁ hadj₂ hw12 hadj_iff x]
theorem exists_ternary_treeDecomposition [Fintype ι] {G : Hypergraph α β}
    (hno_iso : ∀ v ∈ G.vertexSet, ∃ e, G.Inc e v) (hcardE : 2 ≤ G.edgeSet.ncard)
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    (hc1 : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T, τ t = edgeHypergraph G e)
    (hc2 : ∀ t ∈ leafSet T, ∃ e ∈ G.edgeSet, τ t = edgeHypergraph G e)
    (hdeg3 : ∀ t : ι, by classical exact T.degree t ≤ 3) :
    ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ' : ι' → Hypergraph α β),
      IsTreeDecomposition G T' τ' ∧
      treeDecompWidthPlusOne τ' ≤ treeDecompWidthPlusOne τ ∧
      IsTernaryTree T' ∧
      (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T', τ' t = edgeHypergraph G e) ∧
      (∀ t ∈ leafSet T', ∃ e ∈ G.edgeSet, τ' t = edgeHypergraph G e) := by
  classical
  have hmain : ∀ (n : ℕ) (ι₀ : Type) [Fintype ι₀] (T₀ : SimpleGraph ι₀)
      (τ₀ : ι₀ → Hypergraph α β),
      IsTreeDecomposition G T₀ τ₀ →
      (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T₀, τ₀ t = edgeHypergraph G e) →
      (∀ t ∈ leafSet T₀, ∃ e ∈ G.edgeSet, τ₀ t = edgeHypergraph G e) →
      (∀ t : ι₀, T₀.degree t ≤ 3) →
      Fintype.card ι₀ = n →
      ∃ (ι' : Type) (_ : Fintype ι') (T' : SimpleGraph ι') (τ' : ι' → Hypergraph α β),
        IsTreeDecomposition G T' τ' ∧
        treeDecompWidthPlusOne τ' ≤ treeDecompWidthPlusOne τ₀ ∧
        IsTernaryTree T' ∧
        (∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T', τ' t = edgeHypergraph G e) ∧
        (∀ t ∈ leafSet T', ∃ e ∈ G.edgeSet, τ' t = edgeHypergraph G e) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ι₀ _ T₀ τ₀ h₀ h1 h2 hd3 hcard
      by_cases hex2 : ∃ t₀ : ι₀, T₀.degree t₀ = 2
      · obtain ⟨t₀, ht₀_deg⟩ := hex2
        have hcard2 : (T₀.neighborFinset t₀).card = 2 := by
          rw [card_neighborFinset_eq_degree, ht₀_deg]
        obtain ⟨w₁, w₂, hw12, hfin_eq⟩ := Finset.card_eq_two.1 hcard2
        have hadj_iff : ∀ y, T₀.Adj t₀ y ↔ y = w₁ ∨ y = w₂ := by
          intro y
          rw [← mem_neighborFinset, hfin_eq, Finset.mem_insert, Finset.mem_singleton]
        have hadj₁ : T₀.Adj t₀ w₁ := (hadj_iff w₁).2 (Or.inl rfl)
        have hadj₂ : T₀.Adj t₀ w₂ := (hadj_iff w₂).2 (Or.inr rfl)
        have ht₀_not_leaf : t₀ ∉ leafSet T₀ := by
          unfold leafSet IsLeaf
          rw [Set.mem_ofPred_eq]
          omega
        let S : Set ι₀ := {t₀}ᶜ
        let T₁ := suppressVertex T₀ t₀ w₁ w₂
        let τ₁ : S → Hypergraph α β := fun x ↦ τ₀ x.1
        obtain ⟨h₁, hw₁⟩ :=
          suppressVertex_isTreeDecomposition hno_iso h₀ hadj₁ hadj₂ hw12 hadj_iff h1
        have hleaf_iff :=
          mem_leafSet_suppressVertex_iff h₀.isTree hadj₁ hadj₂ hw12 hadj_iff
        have h1' : ∀ e ∈ G.edgeSet, ∃ x ∈ leafSet T₁, τ₁ x = edgeHypergraph G e := by
          intro e heG
          obtain ⟨t, ht_leaf, hτ_t⟩ := h1 e heG
          have ht_ne : t ≠ t₀ := fun h ↦ ht₀_not_leaf (h ▸ ht_leaf)
          exact ⟨⟨t, ht_ne⟩, (hleaf_iff ⟨t, ht_ne⟩).2 ht_leaf, hτ_t⟩
        have h2' : ∀ x ∈ leafSet T₁, ∃ e ∈ G.edgeSet, τ₁ x = edgeHypergraph G e := by
          intro x hx_leaf
          exact h2 x.1 ((hleaf_iff x).1 hx_leaf)
        have hd3' : ∀ x : S, T₁.degree x ≤ 3 := by
          intro x
          rw [degree_suppressVertex h₀.isTree hadj₁ hadj₂ hw12 hadj_iff x]
          exact hd3 x.1
        have hlt : Fintype.card S < n := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx rfl)
        obtain ⟨ι', hfin', T', τ', h', hw', htern', hc1', hc2'⟩ :=
          ih (Fintype.card S) hlt S T₁ τ₁ h₁ h1' h2' hd3' rfl
        exact ⟨ι', hfin', T', τ', h', hw'.trans hw₁, htern', hc1', hc2'⟩
      · push Not at hex2
        have htern : IsTernaryTree T₀ := by
          refine ⟨h₀.isTree, fun v ↦ ?_⟩
          obtain ⟨e₁, he₁, e₂, he₂, he12⟩ :=
            (Set.one_lt_ncard G.edgeSet_finite).1 (by omega : 1 < G.edgeSet.ncard)
          obtain ⟨t₁, _, hτ₁⟩ := h1 e₁ he₁
          obtain ⟨t₂, _, hτ₂⟩ := h1 e₂ he₂
          have ht12 : t₁ ≠ t₂ := by
            rintro rfl
            have hmem : e₁ ∈ (edgeHypergraph G e₂).edgeSet := by
              rw [← hτ₂, hτ₁]
              exact Set.mem_singleton e₁
            exact he12 (Set.mem_singleton_iff.1 hmem)
          have hne_v : ∃ u : ι₀, v ≠ u := by
            by_cases hvt₁ : v = t₁
            · exact ⟨t₂, hvt₁ ▸ ht12⟩
            · exact ⟨t₁, hvt₁⟩
          obtain ⟨u, hvu⟩ := hne_v
          have hdeg_pos : 1 ≤ T₀.degree v := by
            obtain ⟨p, _⟩ := h₀.isTree.connected.exists_isPath v u
            cases p with
            | nil => exact (hvu rfl).elim
            | @cons _ w _ hadj _ =>
              rw [← card_neighborFinset_eq_degree]
              exact Finset.card_pos.2 ⟨w, (mem_neighborFinset T₀ v w).2 hadj⟩
          have hle3 := hd3 v
          have hne2 := hex2 v
          omega
        exact ⟨ι₀, inferInstance, T₀, τ₀, h₀, le_rfl, htern, h1, h2⟩
  let eFin := Fintype.equivFin ι
  have hc1_fin : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet (T.map eFin.toEmbedding),
      (τ ∘ eFin.symm) t = edgeHypergraph G e := by
    intro e heG
    obtain ⟨t, ht_leaf, hτ_t⟩ := hc1 e heG
    refine ⟨eFin t, (isLeaf_map eFin t).2 ht_leaf, ?_⟩
    simpa using hτ_t
  have hc2_fin : ∀ t ∈ leafSet (T.map eFin.toEmbedding),
      ∃ e ∈ G.edgeSet, (τ ∘ eFin.symm) t = edgeHypergraph G e := by
    intro t ht_leaf
    obtain ⟨x, rfl⟩ := eFin.surjective t
    rw [leafSet, Set.mem_ofPred_eq, isLeaf_map] at ht_leaf
    simpa using hc2 x ht_leaf
  have hd3_fin : ∀ t : Fin (Fintype.card ι), (T.map eFin.toEmbedding).degree t ≤ 3 := by
    intro t
    obtain ⟨x, rfl⟩ := eFin.surjective t
    rw [degree_map_equiv T eFin x (inst₂ := by classical infer_instance)]
    exact hdeg3 x
  obtain ⟨ι', hfin', T', τ', h', hw', htern', hc1', hc2'⟩ :=
    hmain _ (Fin (Fintype.card ι)) (T.map eFin.toEmbedding) (τ ∘ eFin.symm)
      (h.relabel eFin) hc1_fin hc2_fin (fun t ↦ by convert hd3_fin t) rfl
  rw [treeDecompWidthPlusOne_comp_equiv] at hw'
  exact ⟨ι', hfin', T', τ', h', hw', htern', hc1', hc2'⟩
theorem exists_branchDecomposition_le_treeDecompWidthPlusOne [Fintype ι] {G : Hypergraph α β}
    {T : SimpleGraph ι} {τ : ι → Hypergraph α β} (h : IsTreeDecomposition G T τ)
    (htern : IsTernaryTree T)
    (hc1 : ∀ e ∈ G.edgeSet, ∃ t ∈ leafSet T, τ t = edgeHypergraph G e)
    (hc2 : ∀ t ∈ leafSet T, ∃ e ∈ G.edgeSet, τ t = edgeHypergraph G e) :
    ∃ σ : ι → β, IsBranchDecomposition G T σ ∧
      branchDecompWidth G T σ ≤ treeDecompWidthPlusOne τ := by
  classical
  by_cases hE : G.edgeSet.Nonempty
  · obtain ⟨e_def, _⟩ := hE
    let σ (t : ι) : β := if ht : t ∈ leafSet T then (hc2 t ht).choose else e_def
    have hσ_mem : ∀ t ∈ leafSet T, σ t ∈ G.edgeSet := by
      intro t ht
      simp only [σ, ht, ↓reduceDIte]
      exact (hc2 t ht).choose_spec.1
    have hσ_eq : ∀ t ∈ leafSet T, τ t = edgeHypergraph G (σ t) := by
      intro t ht
      simp only [σ, ht, ↓reduceDIte]
      exact (hc2 t ht).choose_spec.2
    have hbij : Set.BijOn σ (leafSet T) G.edgeSet := by
      refine ⟨hσ_mem, ?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂ hσ12
        have he1 : σ t₁ ∈ (τ t₁).edgeSet := by
          rw [hσ_eq t₁ ht₁]
          exact Set.mem_singleton _
        have he2 : σ t₁ ∈ (τ t₂).edgeSet := by
          rw [hσ12, hσ_eq t₂ ht₂]
          exact Set.mem_singleton _
        exact h.eq_of_edge_mem he1 he2
      · intro e heG
        obtain ⟨t, ht_leaf, hτ_t⟩ := hc1 e heG
        refine ⟨t, ht_leaf, ?_⟩
        have he_mem : σ t ∈ (edgeHypergraph G e).edgeSet := by
          rw [← hτ_t, hσ_eq t ht_leaf]
          exact Set.mem_singleton _
        exact Set.mem_singleton_iff.1 he_mem
    refine ⟨σ, ⟨htern, hbij⟩, ?_⟩
    rw [branchDecompWidth_le_iff]
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : T.Adj u w := T.mem_edgeSet.1 he
      have hsub : {v ∈ G.vertexSet | ∃ t₁ ∈ leafSet T, ∃ t₂ ∈ leafSet T,
          ¬ (T.deleteEdges {s(u, w)}).Reachable t₁ t₂ ∧ G.Inc (σ t₁) v ∧ G.Inc (σ t₂) v} ⊆
          (τ u).vertexSet := by
        rintro v ⟨_, t₁, ht₁, t₂, ht₂, hnot_reach, hinc₁, hinc₂⟩
        have hv₁ : v ∈ (τ t₁).vertexSet := by
          rw [hσ_eq t₁ ht₁]
          exact hinc₁
        have hv₂ : v ∈ (τ t₂).vertexSet := by
          rw [hσ_eq t₂ ht₂]
          exact hinc₂
        rw [not_reachable_deleteEdges_iff_treeComponent h.isTree hadj] at hnot_reach
        rcases hnot_reach with ⟨hc1_u, hc2_w⟩ | ⟨hc1_w, hc2_u⟩
        · have hp : OnTreePath T t₁ t₂ u :=
            onTreePath_of_mem_treeComponent h.isTree hadj hc1_u hc2_w
          exact (h.inter_le hp).vertexSet_subset ⟨hv₁, hv₂⟩
        · have hp : OnTreePath T t₂ t₁ u :=
            onTreePath_of_mem_treeComponent h.isTree hadj hc2_u hc1_w
          exact (h.inter_le hp).vertexSet_subset ⟨hv₂, hv₁⟩
      exact (Set.ncard_le_ncard hsub (τ u).vertexSet_finite).trans
        (ncard_vertexSet_le_treeDecompWidthPlusOne τ u)
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    have h2 : 2 ≤ (leafSet T).ncard := htern.two_le_ncard_leafSet
    obtain ⟨t, ht_leaf⟩ : (leafSet T).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, heG, _⟩ := hc2 t ht_leaf
    rw [hE] at heG
    exact heG.elim
theorem branchWidth_le_treeWidthPlusOne (G : Hypergraph α β) :
    branchWidth G ≤ treeWidthPlusOne G := by
  by_cases hcard : G.edgeSet.ncard ≤ 1
  · rw [branchWidth_eq_zero_of_ncard_edgeSet_le_one hcard]
    exact Nat.zero_le _
  · push Not at hcard
    let H := G.deleteVertices (isoSet G)
    have hiso : ∀ v ∈ isoSet G, ∀ e, ¬ G.Inc e v := by
      intro v hv
      exact (Set.mem_sep_iff.1 hv).2
    have hbwH : branchWidth H = branchWidth G := branchWidth_deleteVertices_of_isolated hiso
    have htwH : treeWidthPlusOne H ≤ treeWidthPlusOne G :=
      treeWidthPlusOne_deleteVertices_le_of_isolated hiso
    have hcardH : 2 ≤ H.edgeSet.ncard := by
      rw [deleteVertices_edgeSet_of_isolated hiso]
      exact hcard
    have hEH : H.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hno_isoH : ∀ v ∈ H.vertexSet, ∃ e, H.Inc e v :=
      fun _ hv ↦ exists_inc_deleteVertices_isoSet hv
    obtain ⟨ι₀, _, T₀, τ₀, h₀, hw₀⟩ := exists_treeDecomposition_eq_treeWidthPlusOne H
    obtain ⟨ι₁, _, T₁, τ₁, h₁, hw₁, hc1₁, _⟩ := theorem_5_1_claim_1 h₀
    obtain ⟨ι₂, _, T₂, τ₂, h₂, hw₂, hc1₂, hc2₂, hnl₂⟩ :=
      theorem_5_1_claim_2 hno_isoH hEH h₁ hc1₁
    obtain ⟨ι₃, _, T₃, τ₃, h₃, hw₃, hc1₃, hc2₃, _, hd3₃⟩ :=
      theorem_5_1_claim_3 h₂ hc1₂ hc2₂ hnl₂
    obtain ⟨ι₄, _, T₄, τ₄, h₄, hw₄, htern₄, hc1₄, hc2₄⟩ :=
      exists_ternary_treeDecomposition hno_isoH hcardH h₃ hc1₃ hc2₃ hd3₃
    obtain ⟨σ, hbd, hw_bd⟩ :=
      exists_branchDecomposition_le_treeDecompWidthPlusOne h₄ htern₄ hc1₄ hc2₄
    have hbw_le : branchWidth H ≤ branchDecompWidth H T₄ σ :=
      branchWidth_le_of_isBranchDecomposition hbd
    rw [← hbwH]
    exact hbw_le.trans (hw_bd.trans (hw₄.trans (hw₃.trans (hw₂.trans (hw₁.trans
      (hw₀.trans_le htwH))))))
theorem theorem_5_1_proof (G : Hypergraph α β) :
    max (branchWidth G) (maxEdgeSize G) ≤ treeWidthPlusOne G ∧
      treeWidthPlusOne G ≤ max (max (3 * branchWidth G / 2) (maxEdgeSize G)) 1 :=
  ⟨max_le (branchWidth_le_treeWidthPlusOne G) (maxEdgeSize_le_treeWidthPlusOne G),
    treeWidthPlusOne_le_max_branchWidth_maxEdgeSize G⟩
theorem theorem_5_2_proof (G : Hypergraph α β) :
    tangleNumber G ≤ treeWidthPlusOne G ∧ 2 * treeWidthPlusOne G ≤ 3 * tangleNumber G := by
  by_cases hcase : maxEdgeSize G = 0 ∧ G.vertexSet.Nonempty
  · obtain ⟨hγ, hV⟩ := hcase
    obtain ⟨_, htw⟩ := branchWidth_and_treeWidthPlusOne_of_maxEdgeSize_eq_zero hγ hV
    have hθ1 : tangleNumber G = 1 := tangleNumber_eq_one_of_maxEdgeSize_eq_zero hγ hV
    rw [htw, hθ1]
    omega
  · have h43 := theorem_4_3_proof G hcase
    have hle : tangleNumber G ≤ treeWidthPlusOne G := by
      rw [← h43]
      exact (theorem_5_1_proof G).1
    have hle2 : 2 * treeWidthPlusOne G ≤ 3 * tangleNumber G := by
      rw [← h43]
      by_cases hγ : maxEdgeSize G = 0
      · have hV : G.vertexSet = ∅ :=
          Set.not_nonempty_iff_eq_empty.1 fun hne ↦ hcase ⟨hγ, hne⟩
        exact two_mul_treeWidthPlusOne_le_three_mul_max (Or.inr hV)
      · exact two_mul_treeWidthPlusOne_le_three_mul_max
          (Or.inl (Nat.one_le_iff_ne_zero.2 hγ))
    exact ⟨hle, hle2⟩
theorem theorem_5_2_statement : Theorem52Statement :=
  fun G ↦ theorem_5_2_proof G
end GraphMinor.GM10
end

open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open GraphMinor GraphMinor.GM10

variable {α β : Type}

abbrev Rows (α β : Type) := ↥(finiteIncidences α β).exists.choose

noncomputable def incidCode (α β : Type) : Hypergraph α β ≃ Rows α β where
  toFun G := ⟨(G.vertexSet,G.edgeSet,G.Inc), ((finiteIncidences α β).exists.choose_spec _ _ _).mpr
    ⟨G.vertex_mem_of_inc,G.edge_mem_of_inc,G.vertexSet_finite,G.edgeSet_finite⟩⟩
  invFun X :=
    let h := ((finiteIncidences α β).exists.choose_spec X.1.1 X.1.2.1 X.1.2.2).mp X.property
    ⟨X.1.1,X.1.2.1,X.1.2.2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem readSep (G A B : Hypergraph α β) :
    let c := incidCode α β
    (separationsOn α β).exists.choose (c G) (c A) (c B) ↔ G.IsSeparation A B := by
  intro c
  have hh (X Y : Hypergraph α β) : (c X).val = (c Y).val ↔ X = Y :=
    Subtype.val_injective.eq_iff.trans c.injective.eq_iff
  rw [(separationsOn α β).exists.choose_spec]
  constructor
  · rintro ⟨⟨a,b,d⟩,⟨e,f,g⟩,h,i⟩
    exact ⟨⟨a,b,d⟩,⟨e,f,g⟩,(hh (A ∪ B) G).mp h,i⟩
  · rintro ⟨⟨a,b,d⟩,⟨e,f,g⟩,h,i⟩
    exact ⟨⟨a,b,d⟩,⟨e,f,g⟩,(hh (A ∪ B) G).mpr h,i⟩

noncomputable def pairCode (α β : Type) :
    Set (Hypergraph α β × Hypergraph α β) ≃ Set (Rows α β × Rows α β) where
  toFun T := {p | ((incidCode α β).symm p.1,(incidCode α β).symm p.2) ∈ T}
  invFun T := {p | (incidCode α β p.1,incidCode α β p.2) ∈ T}
  left_inv _ := rfl
  right_inv _ := rfl

theorem readTangle (G : Hypergraph α β) (k : ℕ) (T : Set (Hypergraph α β × Hypergraph α β)) :
    (tanglesOn α β).exists.choose (incidCode α β G) k (pairCode α β T) ↔ IsTangle G k T := by
  let c := incidCode α β
  have hn (A B : Hypergraph α β) : (c A).val ≠ (c B).val ↔ A ≠ B :=
    not_congr (Subtype.val_injective.eq_iff.trans c.injective.eq_iff)
  rw [(tanglesOn α β).exists.choose_spec]
  constructor
  · rintro ⟨a,b,d,e,f,g⟩
    exact ⟨a, fun A B h => (readSep G A B).mp (b (c A) (c B) h),
      fun A B h => d (c A) (c B) h,
      fun A B h l => e (c A) (c B) ((readSep G A B).mpr h) l,
      fun A B C D E F h i j => (hn (A ∪ C ∪ E) G).mp (f (c A) (c B) (c C) (c D) (c E) (c F) h i j),
      fun A B h => g (c A) (c B) h⟩
  · intro h
    exact ⟨h.one_le, fun A B e => (readSep G (c.symm A) (c.symm B)).mpr (h.isSeparation e),
      fun _ _ e => h.order_lt e,
      fun A B e => h.axiom1 ((readSep G (c.symm A) (c.symm B)).mp e),
      fun A B C D E F t u v => (hn (c.symm A ∪ c.symm C ∪ c.symm E) G).mpr (h.axiom2 t u v),
      fun _ _ e => h.axiom3 e⟩

theorem readTree {ι : Type} [Fintype ι] (G : Hypergraph α β) (T : SimpleGraph ι)
    (d : ι → Hypergraph α β) :
    (treeData α β ι).choose (incidCode α β G) T (fun i => incidCode α β (d i)) ↔
      GraphMinor.GM10.IsTreeDecomposition G T d := by
  rw [(treeData α β ι).choose_spec]
  let c := incidCode α β
  have e : (c (Hypergraph.biUnion Finset.univ d)).val = (c G).val ↔
      Hypergraph.biUnion Finset.univ d = G :=
    Subtype.val_injective.eq_iff.trans c.injective.eq_iff
  constructor
  · rintro ⟨a,b,f,g,h⟩
    exact ⟨a,fun i => ⟨(b i).1,(b i).2.1,(b i).2.2⟩,e.mp f,fun {i j} => g i j,
      fun {i j k} u => ⟨(h i j k u).1,(h i j k u).2.1,(h i j k u).2.2⟩⟩
  · rintro ⟨a,b,f,g,h⟩
    refine ⟨a,?_,e.mpr f,fun i j => @g i j,?_⟩
    · intro i
      obtain ⟨x,y,z⟩ := b i
      exact ⟨x,y,z⟩
    · intro i j k u
      obtain ⟨x,y,z⟩ := @h i j k u
      exact ⟨x,y,z⟩

theorem readTangleNum (G : Hypergraph α β) :
    sSup {k : ℕ | ∃ W, (tanglesOn α β).exists.choose (incidCode α β G) k W} = tangleNumber G := by
  apply congrArg sSup
  apply Set.ext
  intro k
  constructor
  · rintro ⟨W,h⟩
    obtain ⟨T,rfl⟩ := (pairCode α β).surjective W
    exact ⟨T,(readTangle G k T).mp h⟩
  · rintro ⟨T,h⟩
    exact ⟨_,(readTangle G k T).mpr h⟩

theorem readWidth (G : Hypergraph α β) :
    sInf {n : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (d : ι → Rows α β),
      (treeData α β ι).choose (incidCode α β G) T d ∧ sSup (Set.range fun i => (d i).val.1.ncard) = n} =
      treeWidthPlusOne G := by
  apply congrArg sInf
  apply Set.ext
  intro n
  constructor
  · rintro ⟨ι,t,T,d,h,e⟩
    let f := fun i => (incidCode α β).symm (d i)
    exact ⟨ι,t,T,f,(readTree G T f).mp h,e⟩
  · rintro ⟨ι,t,T,f,h,e⟩
    exact ⟨ι,t,T,_,(readTree G T f).mpr h,e⟩

theorem readWidthBounds : widthBounds.choose ↔ GraphMinor.GM10.Theorem52Statement := by
  rw [widthBounds.choose_spec]
  constructor
  · intro h α β G
    have a := h α β (incidCode α β G)
    dsimp only at a
    rw [readTangleNum,readWidth] at a
    exact a
  · intro h α β R A
    obtain ⟨G,rfl⟩ := (incidCode α β).surjective A
    dsimp only [R]
    rw [readTangleNum,readWidth]
    exact h G

theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  readWidthBounds.mpr GraphMinor.GM10.theorem_5_2_statement

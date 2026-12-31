import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
set_option maxHeartbeats 1800000 in
theorem allCuffs :
    let P := EuclideanSpace ℝ (Fin 2)
    let centre := fun i : ℕ => (!₂[3 * (i : ℝ), 0] : P)
    let mirror := fun u : P => (!₂[u 0, -u 1] : P)
    let base := fun n : ℕ => {p : OnePoint P | ∀ i < n, ∀ x : P, p = x → 1 ≤ dist x (centre i)}
    ∃ laws : Prop, laws ↔
    ∀ glue : (a b n : ℕ) → base n → base n → Prop,
    (∀ (a b n : ℕ) (x y : base n), glue a b n x y ↔
      (∃ i < a, ∃ u : P, ‖u‖ = 1 ∧ x.1 = ((centre (2*i) + u : P) : OnePoint P) ∧
          y.1 = ((centre (2*i+1) + mirror u : P) : OnePoint P)) ∨
      (∃ i < b, ∃ u : P, ‖u‖ = 1 ∧ x.1 = ((centre (2*a+i) + u : P) : OnePoint P) ∧
          y.1 = ((centre (2*a+i) - u : P) : OnePoint P))) →
    let EuclideanPlane := P
    let ClosedUnitDisc := Metric.closedBall (0 : P) 1
    let OpenUnitDisc := Metric.ball (0 : P) 1
    let ClosedCylinder := Set.Icc (1 : ℝ) 2 ×ˢ (Set.univ : Set Circle)
    let SurfaceModel := fun (a b c : ℕ) => Quot (glue a b (2*a+b+c))
    letI : ∀ a b c : ℕ, TopologicalSpace (SurfaceModel a b c) :=
      fun a b c => inferInstanceAs (TopologicalSpace (Quot (glue a b (2*a+b+c))))
    let componentsIn {S : Type} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
      (connectedComponentIn F) '' F
    let IsInteriorPoint {S : Type} [TopologicalSpace S] (x : S) : Prop :=
      ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ OpenUnitDisc)
    let IsManifoldPoint {S : Type} [TopologicalSpace S] (x : S) : Prop :=
      ∃ (U : Set S) (V : Set (EuclideanHalfSpace 2)),
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)
    let bd (S : Type) [TopologicalSpace S] : Set S :=
      {x : S | ¬ IsInteriorPoint x}
    let IsSurface (S : Type) [TopologicalSpace S] : Prop :=
      CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsManifoldPoint x
    let IsCuff {S : Type} [TopologicalSpace S] (C : Set S) : Prop :=
      C ∈ componentsIn (bd S)
    let cuffs (S : Type) [TopologicalSpace S] : Set (Set S) :=
      componentsIn (bd S)
    let IsClosedDisc {S : Type} [TopologicalSpace S] (Δ : Set S) : Prop :=
      Nonempty (ClosedUnitDisc ≃ₜ Δ)
    let discBd {S : Type} [TopologicalSpace S] (Δ : Set S) : Set S :=
      Subtype.val '' (bd Δ)
    let IsLineWithEnds {S : Type} [TopologicalSpace S] (L : Set S) (u v : S) : Prop :=
      ∃ f : unitInterval ≃ₜ L, (f 0).1 = u ∧ (f 1).1 = v
    let IsOArc {S : Type} [TopologicalSpace S] (F : Set S) : Prop :=
      Nonempty (Circle ≃ₜ F)
    let IsArcConnected {S : Type} [TopologicalSpace S] (Z : Set S) : Prop :=
      ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ∃ L : Set S, L ⊆ Z ∧ IsLineWithEnds L a b
    let IsLocallyArcConnected {S : Type} [TopologicalSpace S] (Z : Set S) : Prop :=
      ∀ z ∈ Z, ∀ A : Set S, IsOpen A → z ∈ A →
        ∃ A' : Set S, A' ⊆ A ∧ z ∈ A' ∧ IsOpen A' ∧ IsArcConnected (Z ∩ A')
    let IsSolid {S : Type} [TopologicalSpace S] (Z : Set S) : Prop :=
      IsLocallyArcConnected Z ∧ IsClosed Z
    let IsPlanar {S : Type} [TopologicalSpace S] (X : Set S) : Prop :=
      ∃ Δ : Set S, IsClosedDisc Δ ∧ X ⊆ Δ

    ∀ cap : ∀ {S : Type} [TopologicalSpace S], Set S → ∀ (Y : Type) [TopologicalSpace Y], (S → Y) → Set Y → Prop,
    (∀ (S : Type) [TopologicalSpace S] (C : Set S) (Y : Type) [TopologicalSpace Y] (j : S → Y) (D : Set Y),
      cap C Y j D ↔ IsCuff C ∧ IsSurface Y ∧ IsEmbedding j ∧ IsClosedDisc D ∧ discBd D = j '' C ∧
        range j ∪ D = univ ∧ range j ∩ D = j '' C) →
    let w := fun (a b c k : ℕ) =>
      (Finset.range (2 * (2 * a + b + c - 1) + 1)).sup fun i =>
        (smallForestSize (SurfaceModel a b i)).choose (2*k) (3 * (2*a + b + c - 1))
    let mu := fun (a b c k : ℕ) => 2 * (2*a+b+c) * (k + w a b c k) + 2 * k
    let v := fun (a b c k : ℕ) => 6 * (2*a+b+c-1) * (w a b c k + 2 * mu a b c k + 1) + 2*k
    (∀ a b c k, v a b c k ≤ v a b (c+1) k) ∧
    ∀ a b c k : ℕ, 3 ≤ 3*a+3*b+c →
    ∀ (S : Type) [TopologicalSpace S] [T1Space S],
      let capped := fun (C X : Set S) =>
        IsCuff C ∧
          (∃ (Y : Type) (_ : TopologicalSpace Y) (j : S → Y) (D : Set Y), cap C Y j D ∧ IsPlanar (j '' X)) ∧
          (∀ (Y : Type) [TopologicalSpace Y] (j : S → Y) (D : Set Y), cap C Y j D → IsPlanar (j '' X))
      let surrounds := fun (X C : Set S) => C ∈ cuffs S ∧ capped C X ∧ ¬ IsPlanar X
      let near := fun X => IsPlanar X ∨ ∃ C ∈ cuffs S, capped C X
      let alpha := fun (U V : Set S) => sInf {n : ℕ | ∃ X : Set S,
        (IsSolid X ∧ IsConnected X ∧ X ∩ U ⊆ V ∧ ¬ near X) ∧ (X ∩ V).ncard = n}
      IsSurface S → Nonempty (S ≃ₜ SurfaceModel a b c) →
      ∀ U V A B : Set S, (drawingSets S).choose U V → (drawingSets S).choose A B →
      (bd S ∩ U ⊆ V ∧ ∀ C ∈ cuffs S, ∀ F : Set S, F ∩ U ⊆ V → IsOArc F → surrounds F C →
        (V ∩ C).ncard ≤ (V ∩ F).ncard) →
      42*k*v a b (c+1) k ≤ alpha U V → (V ∩ bd S).ncard + 2*c + 2 ≤ 2*k →
      (vertexForests S).choose A B → V ∩ bd S = B ∩ bd S →
      (fittingForest S).choose U V A B := by
  intro P centre mirror base
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  boundedMatching.choose → manyCuffs.choose → forestBound.choose ∧ allCuffs.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  allCuffs.choose → metricFacts.choose → connectDiscs.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 :=
  fun a b e f p x y z => ⟨(a e f p x y z).1,b e f p x (a e f p x y z).2⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

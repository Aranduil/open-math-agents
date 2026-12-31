import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open unitInterval
set_option maxHeartbeats 850000 in
theorem planeCriteria :
    ∃ q : Prop, q ↔
    let EuclideanPlane := EuclideanSpace ℝ (Fin 2)
    let ClosedUnitDisc := Metric.closedBall (0 : EuclideanPlane) 1
    let OpenUnitDisc := Metric.ball (0 : EuclideanPlane) 1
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
    let null := fun {S : Type} [TopologicalSpace S] (F : Set S) =>
      ∃ φ : Circle ≃ₜ F, ∃ c ∈ (univ : Set S), ∃ ψ : C(Circle × unitInterval, S),
        (∀ p, ψ p ∈ (univ : Set S)) ∧ (∀ x, ψ (x, 0) = (φ x).1) ∧ (∀ x, ψ (x, 1) = c)
    (∀ (S : Type) [TopologicalSpace S], IsSurface S → ConnectedSpace S →
      ∀ X : Set S, IsSolid X → X ≠ univ →
        (IsPlanar X ↔ ∀ F : Set S, IsOArc F → F ⊆ X → null F)) ∧
    (∀ (S : Type) [TopologicalSpace S], IsSurface S → ConnectedSpace S →
      ∀ U V : Set S, (drawingSets S).choose U V → bd S ∩ U ⊆ V →
      ∀ R : Set (Set S), R ⊆ componentsIn (univ \ U) → closure (⋃₀ R) ≠ univ →
      (IsPlanar (closure (⋃₀ R)) ↔
        ∀ F : Set S, F ∩ U ⊆ V → IsOArc F → F ⊆ closure (⋃₀ R) → null F)) := by
  exact ⟨_,Iff.rfl⟩

set_option maxHeartbeats 1800000 in
theorem forestBound :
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
    ∃ v : ℕ → ℕ → ℕ → ℕ → ℕ, ∀ (S : Type) [TopologicalSpace S] [T1Space S],
      let capped := fun (C X : Set S) =>
        IsCuff C ∧
          (∃ (Y : Type) (_ : TopologicalSpace Y) (j : S → Y) (D : Set Y), cap C Y j D ∧ IsPlanar (j '' X)) ∧
          (∀ (Y : Type) [TopologicalSpace Y] (j : S → Y) (D : Set Y), cap C Y j D → IsPlanar (j '' X))
      let surrounds := fun (X C : Set S) => C ∈ cuffs S ∧ capped C X ∧ ¬ IsPlanar X
      let near := fun X => IsPlanar X ∨ ∃ C ∈ cuffs S, capped C X
      let alpha := fun (U V : Set S) => sInf {n : ℕ | ∃ X : Set S,
        (IsSolid X ∧ IsConnected X ∧ X ∩ U ⊆ V ∧ ¬ near X) ∧ (X ∩ V).ncard = n}
      IsSurface S → ∀ a b c z : ℕ, 3 ≤ 3*a + 3*b + c → Nonempty (S ≃ₜ SurfaceModel a b c) →
      ∀ U V A B : Set S, (drawingSets S).choose U V → (drawingSets S).choose A B →
      (bd S ∩ U ⊆ V ∧ ∀ C ∈ cuffs S, ∀ F : Set S, F ∩ U ⊆ V → IsOArc F → surrounds F C →
        (V ∩ C).ncard ≤ (V ∩ F).ncard) →
      (V ∩ bd S).ncard ≤ z → 42 * (z+c+1) * v a b (c+1) (z+c+1) ≤ alpha U V →
      (bd S ∩ A ⊆ B ∧ ∀ u L F, (walkData S).choose A B u u L F → L.tail.Nodup ∧ F.Nodup → F.length = 0) →
      V ∩ bd S = B ∩ bd S →
      ∀ (p : ℕ) (Zs : Fin p → Set S), (∀ j, Zs j ⊆ B ∩ bd S) →
      (∀ i j, i ≠ j → Disjoint (Zs i) (Zs j)) →
      (∀ j, ∀ x ∈ Zs j, ∀ y ∈ B ∩ bd S, (∃ L F, (walkData S).choose A B x y L F) ↔ y ∈ Zs j) →
      (connectingSets S p).choose U V (B ∩ bd S) Zs := by
  intro P centre mirror base
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → planeCriteria.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → forestBound.choose ∧ (OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.metricFacts.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.connectDiscs.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose)

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose →
  chordLinks.choose → planeCriteria.choose → forestBound.choose → connectDiscs.choose

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  fun a b c e f d z => by
    have x := b e f (a e)
    have y := c e f d z (a e) x.1
    exact ⟨x.2 d y,y⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

theorem chartOf (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Graph S (Set S) → Prop, ∀ U V G,
      q U V G ↔ (drawingSets S).choose U V ∧ V(G) = V ∧
        ∀ e x y, G.IsLink e x y ↔ e ∈ ed U V ∧ x ∈ V ∧ y ∈ V ∧ closure e ∩ V = {x,y} := by
  intro ed
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem graphPart (S : Type) :
    let conn := fun G : Graph S (Set S) => V(G).Nonempty ∧ ∀ u ∈ V(G), ∀ v ∈ V(G),
      ∀ r : S → S → Prop, (∀ x ∈ V(G), r x x) →
        (∀ x y z e, G.IsLink e x y → r y z → r x z) → r u v
    ∃ q : Graph S (Set S) → Graph S (Set S) → Prop, ∀ C G, q C G ↔
      C ≤ G ∧ conn C ∧ ∀ K, C ≤ K → K ≤ G → conn K → K = C := by
  intro conn
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem vertexPieces (S : Type) [TopologicalSpace S] :
    ∃ q : Graph S (Set S) → Set S → Prop, ∀ H V,
      q H V ↔ ∃ U G, (chartOf S).choose U V G ∧ (graphPart S).choose G H := by
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem drawnPaths (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → S → S → Prop, ∀ U V a b, q U V a b ↔
      ∃ L F, (walkData S).choose U V a b L F ∧ L.Nodup ∧ V = {x | x ∈ L} ∧ ed U V = {e | e ∈ F} := by
  intro ed
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

set_option maxHeartbeats 1700000 in
theorem arcPaths : ∃ p : Prop, p ↔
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
    let IsClosedDisc {S : Type} [TopologicalSpace S] (Δ : Set S) : Prop :=
      Nonempty (ClosedUnitDisc ≃ₜ Δ)
    let discBd {S : Type} [TopologicalSpace S] (Δ : Set S) : Set S :=
      Subtype.val '' (bd Δ)
    let IsCuff {S : Type} [TopologicalSpace S] (C : Set S) : Prop :=
      C ∈ componentsIn (bd S)
    let cuffs (S : Type) [TopologicalSpace S] : Set (Set S) :=
      componentsIn (bd S)
    let IsLineWithEnds {S : Type} [TopologicalSpace S] (L : Set S) (u v : S) : Prop :=
      ∃ f : unitInterval ≃ₜ L, (f 0).1 = u ∧ (f 1).1 = v
    let IsProperIArc {S : Type} [TopologicalSpace S] (F : Set S) : Prop :=
      ∃ u v : S, u ≠ v ∧ F ∩ bd S = {u, v} ∧ IsLineWithEnds F u v
    let IsOArc {S : Type} [TopologicalSpace S] (F : Set S) : Prop :=
      Nonempty (Circle ≃ₜ F)
    let ClosedCurvesHomotopicIn {S : Type} [TopologicalSpace S] (Z : Set S)
        (φ₀ φ₁ : C(Circle, S)) : Prop :=
      ∃ ψ : C(Circle × unitInterval, S),
        (∀ p, ψ p ∈ Z) ∧
        (∀ x, ψ (x, 0) = φ₀ x) ∧
        (∀ x, ψ (x, 1) = φ₁ x)
    let ClosedCurveIsNullHomotopicIn {S : Type} [TopologicalSpace S] (Z : Set S)
        (φ : C(Circle, S)) : Prop :=
      ∃ c : S, c ∈ Z ∧ ClosedCurvesHomotopicIn Z φ (ContinuousMap.const Circle c)
    let IsNullHomotopicOArcIn {S : Type} [TopologicalSpace S] (Z : Set S) (F : Set S) : Prop :=
      ∃ φ : Circle ≃ₜ F,
        ClosedCurveIsNullHomotopicIn Z ⟨fun x => (φ x).1, continuous_subtype_val.comp φ.continuous⟩
    let IsNullHomotopicOArc {S : Type} [TopologicalSpace S] (F : Set S) : Prop :=
      IsNullHomotopicOArcIn Set.univ F
    ∀ cap : ∀ {S : Type} [TopologicalSpace S], Set S → ∀ (Y : Type) [TopologicalSpace Y], (S → Y) → Set Y → Prop,
    (∀ (S : Type) [TopologicalSpace S] (C : Set S) (Y : Type) [TopologicalSpace Y] (j : S → Y) (D : Set Y),
      cap C Y j D ↔ IsCuff C ∧ IsSurface Y ∧ IsEmbedding j ∧ IsClosedDisc D ∧ discBd D = j '' C ∧
        range j ∪ D = univ ∧ range j ∩ D = j '' C) →
    (∀ (S : Type) [TopologicalSpace S], IsSurface S → IsClosedDisc (univ : Set S) →
      ∀ (U V A B : Set S) (H : Graph S (Set S)), (drawingSets S).choose U V → (chartOf S).choose A B H →
      bd S ∩ U ⊆ V → (vertexForests S).choose A B → B ∩ bd S = V ∩ bd S →
      (∀ (F : Set S) (s t : S) (C₁ C₂ : Set S), F ∩ U ⊆ V → IsProperIArc F → IsLineWithEnds F s t →
        componentsIn (bd S \ {s,t}) = {C₁,C₂} → C₁ ≠ C₂ →
        {X : Set S | (vertexPieces S).choose H X ∧ (X ∩ C₁).Nonempty ∧ (X ∩ C₂).Nonempty ∧ s ∉ X ∧ t ∉ X}.ncard ≤
          (V ∩ (F \ {s,t})).ncard) →
      (fittingForest S).choose U V A B) ∧
    (∀ (S : Type) [TopologicalSpace S] [T1Space S], IsSurface S → ConnectedSpace S →
      ∀ (U V : Set S), (drawingSets S).choose U V → bd S ∩ U ⊆ V → ∀ n : ℕ,
      (∀ L : Set S, L ∩ U ⊆ V → IsOArc L → (V ∩ L).ncard ≤ n →
        IsNullHomotopicOArc L ∨ ∃ C ∈ cuffs S, (IsCuff C ∧ IsOArc L ∧
          ∀ (Y : Type) [TopologicalSpace Y] (j : S → Y) (D : Set Y), cap C Y j D →
          IsNullHomotopicOArc (j '' L)) ∧ V ∩ C ⊆ L) →
      (∀ C ∈ cuffs S, (V ∩ C).Nonempty) → ∀ C C' : Set S, C ∈ cuffs S → C' ∈ cuffs S → C ≠ C' →
      ∀ z ∈ V, z ∈ C → ∀ m : ℕ, m + (V ∩ C).ncard ≤ n →
      ∃ (A B : Fin (m+1) → Set S) (s t : Fin (m+1) → S), (∀ i, (drawingSets S).choose (A i) (B i)) ∧
        (∀ i, (B i ⊆ V ∧ (cellsOn S).exists.choose (A i) (B i) ⊆ (cellsOn S).exists.choose U V) ∧
          s i = z ∧ t i ∈ V ∩ (bd S \ C) ∧ (drawnPaths S).choose (A i) (B i) (s i) (t i)) ∧
        ∀ i j, i ≠ j → Disjoint (B i \ {s i,t i}) (B j \ {s j,t j})) := by
  exact ⟨_,Iff.rfl⟩

set_option maxHeartbeats 1100000 in
theorem seamNumbers (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → Set S → Set S → ℕ → ℕ → Prop, ∀ U V A B m r,
      q U V A B m r ↔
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
    let IsClosedDisc {S : Type} [TopologicalSpace S] (Δ : Set S) : Prop :=
      Nonempty (ClosedUnitDisc ≃ₜ Δ)
    let cuffs (S : Type) [TopologicalSpace S] : Set (Set S) :=
      componentsIn (bd S)
    A ∩ U ⊆ V ∧ 0 < r ∧
      ∃ (Y : Type) (_ : TopologicalSpace Y), IsSurface Y ∧ IsClosedDisc (univ : Set Y) ∧
      ∃ (f g : Fin r → C(unitInterval,Y)) (φ : Y → S),
        (∀ i, Function.Injective (f i)) ∧ (∀ i, range (f i) ⊆ bd Y) ∧
        (∀ i, Function.Injective (g i)) ∧ (∀ i, range (g i) ⊆ bd Y) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Ioo (0 : unitInterval) 1, f i x ∉ range (f j)) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Ioo (0 : unitInterval) 1, g i x ∉ range (g j)) ∧
        (∀ i j, ∀ x ∈ Ioo (0 : unitInterval) 1, f i x ∉ range (g j)) ∧
        (∀ i j, ∀ x ∈ Ioo (0 : unitInterval) 1, g i x ∉ range (f j)) ∧
        Topology.IsQuotientMap φ ∧ (∀ i x, φ (f i x) = φ (g i x)) ∧
        (∀ x ∈ (bd Y)ᶜ, ∀ y : Y, φ x = φ y → x = y) ∧
        (∀ x y, φ x = φ y ↔ Relation.EqvGen
          (fun a b : Y => ∃ (i : Fin r) (t : unitInterval), a = f i t ∧ b = g i t) x y) ∧
        A = φ '' bd Y ∧ B = {z | ∃ i, φ (f i 0) = z ∨ φ (f i 1) = z} ∧ m = (φ ⁻¹' V ∩ bd Y).ncard := by
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem leastSeams (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → Set S → Set S → Prop, ∀ U V A B,
      q U V A B ↔ ∃ m r, (seamNumbers S).choose U V A B m r ∧
        ∀ X Y n k, (drawingSets S).choose X Y → (seamNumbers S).choose U V X Y n k →
          m ≤ n ∧ (n ≤ m → r ≤ k) := by
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

set_option maxHeartbeats 1400000 in
theorem seamBounds :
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
    let cuffs (S : Type) [TopologicalSpace S] : Set (Set S) :=
      componentsIn (bd S)
    ∀ (S : Type) [TopologicalSpace S] [T1Space S],
    let ed := (cellsOn S).exists.choose
    let val := fun (U V : Set S) (v : S) =>
      let incid := fun e => v ∈ V ∧ (e ∈ ed U V ∨ e ∈ connectedComponentIn (univ \ U) '' (univ \ U)) ∧ v ∈ closure e
      {e ∈ ed U V | incid e ∧ (closure e \ e).ncard = 2}.ncard +
        2 * {e ∈ ed U V | incid e ∧ (closure e \ e).ncard = 1}.ncard
    IsSurface S →
    (ConnectedSpace S → 2 ≤ (cuffs S).ncard → ∀ U V : Set S, (drawingSets S).choose U V →
      bd S ∩ U ⊆ V → ∃ A B, (drawingSets S).choose A B ∧ (leastSeams S).choose U V A B) ∧
    (∀ U V A B : Set S, (drawingSets S).choose U V → (drawingSets S).choose A B →
      bd S ∩ U ⊆ V → (leastSeams S).choose U V A B →
      (ConnectedSpace S → ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 0) →
        ¬ Nonempty (S ≃ₜ SurfaceModel 0 0 1) → ¬ Nonempty (S ≃ₜ SurfaceModel 0 1 0) →
        ∀ x ∈ B, 3 ≤ val A B x) ∧
      (∀ a b c : ℕ, 2*a+b+c > 1 → Nonempty (S ≃ₜ SurfaceModel a b c) →
        B.ncard ≤ 2*(2*a+b+c-1) ∧ (ed A B).ncard ≤ 3*(2*a+b+c-1))) := by
  intro P centre mirror base
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose → arcPaths.choose
def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose → seamBounds.choose
def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  boundedMatching.choose → arcPaths.choose → seamBounds.choose → shortArcs.choose

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 :=
  fun a b c e f p x y => c e f p x y (a e f p x) (b e f p x)

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

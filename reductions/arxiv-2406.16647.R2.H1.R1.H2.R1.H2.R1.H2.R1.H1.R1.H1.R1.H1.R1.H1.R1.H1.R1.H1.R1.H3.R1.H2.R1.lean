import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

set_option maxHeartbeats 1600000 in
theorem arcSystems : ∃ q : Prop, q ↔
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
    let IsClosedSurface (S : Type) [TopologicalSpace S] : Prop :=
      CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsInteriorPoint x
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
    let IsProperIArc {S : Type} [TopologicalSpace S] (F : Set S) : Prop :=
      ∃ u v : S, u ≠ v ∧ F ∩ bd S = {u, v} ∧ IsLineWithEnds F u v
    let IsSphere (S : Type) [TopologicalSpace S] : Prop :=
      Nonempty (S ≃ₜ OnePoint EuclideanPlane)
    let IsArcMap {X : Type} [TopologicalSpace X] (e : unitInterval → X) : Prop :=
      Continuous e ∧ Function.Injective e
    let PreservesCircleOrientation (h : Circle ≃ₜ Circle) : Prop :=
      ∃ l : ℝ → ℝ, Continuous l ∧ StrictMono l ∧ ∀ t : ℝ, h (Circle.exp t) = Circle.exp (l t)
    let HasNullSignature {S : Type} [TopologicalSpace S] (α : S ≃ₜ S) : Prop :=
      ∀ (C : Set S) (φ : Circle ≃ₜ C), C ∈ cuffs S →
        ∃ h : Circle ≃ₜ Circle, PreservesCircleOrientation h ∧ ∀ x, α (φ x).1 = (φ (h x)).1
    let DiscUnionStatement : Prop :=
      ∀ {S : Type} [TopologicalSpace S] [T2Space S] (Δ₁ Δ₂ L : Set S) (s t : S),
        IsClosedDisc Δ₁ → IsClosedDisc Δ₂ → IsLineWithEnds L s t → Δ₁ ∩ Δ₂ = L →
        L ⊆ discBd Δ₁ → L ⊆ discBd Δ₂ →
        IsClosedDisc (Δ₁ ∪ Δ₂) ∧ discBd (Δ₁ ∪ Δ₂) = (discBd Δ₁ ∪ discBd Δ₂) \ (L \ {s, t})
    let DiscDifferenceStatement : Prop :=
      ∀ {S : Type} [TopologicalSpace S] [T2Space S] (Δ₁ Δ₂ L : Set S) (s t : S),
        IsClosedDisc Δ₁ → IsClosedDisc Δ₂ → Δ₁ ⊆ Δ₂ → IsLineWithEnds L s t →
        discBd Δ₁ ∩ discBd Δ₂ = L →
        IsClosedDisc (closure (Δ₂ \ Δ₁)) ∧
          discBd (closure (Δ₂ \ Δ₁)) = (discBd Δ₁ ∪ discBd Δ₂) \ (L \ {s, t}) ∧
          closure (Δ₂ \ Δ₁) ∩ Δ₁ = discBd Δ₁ \ (L \ {s, t})
    let SphereDiscStatement : Prop :=
      ∀ (S : Type) [TopologicalSpace S], IsSphere S → ∀ F : Set S, IsOArc F →
        ∃ Δ₁ Δ₂ : Set S, Δ₁ ≠ Δ₂ ∧ IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧
          discBd Δ₁ = F ∧ discBd Δ₂ = F ∧ Δ₁ ∪ Δ₂ = univ ∧ Δ₁ ∩ Δ₂ = F ∧
          componentsIn (univ \ F) = {Δ₁ \ F, Δ₂ \ F} ∧
          ∀ Δ : Set S, IsClosedDisc Δ → discBd Δ = F → Δ = Δ₁ ∨ Δ = Δ₂
    let SimilarArcsFiniteStatement : Prop :=
      ∀ (S : Type) [TopologicalSpace S], IsSurface S →
        ∃ 𝓕 : Set (Set S), 𝓕.Finite ∧ ∀ F : Set S, IsProperIArc F →
          ∃ F₀ ∈ 𝓕, ∃ α : S ≃ₜ S, α '' F₀ = F
    let ParallelArcsStatement : Prop :=
      ∀ (S : Type) [TopologicalSpace S] (F F' : Set S) (s t : S) (α : S ≃ₜ S), IsSurface S →
        s ≠ t → F ∩ bd S = {s, t} → F' ∩ bd S = {s, t} → IsLineWithEnds F s t → IsLineWithEnds F' s t →
        α '' F = F' → α s = s → α t = t → HasNullSignature α →
        ∃ β : S ≃ₜ S, β '' F = F' ∧ ∀ x ∈ bd S, β x = x
    let discInt := fun {S : Type} [TopologicalSpace S] (D : Set S) => D \ discBd D
    (DiscUnionStatement) ∧
    (DiscDifferenceStatement) ∧
    (SphereDiscStatement) ∧
    (SimilarArcsFiniteStatement) ∧
    (ParallelArcsStatement) ∧
    (∀ {S : Type} [TopologicalSpace S] [T2Space S] (hman : ∀ x : S, IsManifoldPoint x) {Y P : Set S}
        (H : ∀ F : Set S, F ⊆ Y → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y ∧ IsClosedDisc Δ ∧ discBd Δ = F)
        (hPY : P ⊆ Y) (hP : IsOArc P) {x y : S} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
        (n : ℕ),
        ∀ (D : Set S) (F : Set (Set S)), D ⊆ Y → IsClosedDisc D → x ∈ D → y ∈ D → F.Finite →
          F.ncard ≤ n → (∀ J ∈ F, IsPreconnected J) → ⋃₀ F = P \ D →
          ∃ D' : Set S, D' ⊆ Y ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ P ⊆ D') ∧
    (∀ {T : Type} [TopologicalSpace T] (hT : IsClosedSurface T) {a : unitInterval → T} (ha : IsArcMap a),
        ∃ D, IsClosedDisc D ∧ range a ⊆ discInt D) ∧
    (∀ {T : Type} [TopologicalSpace T] (hT : IsClosedSurface T) {L : Set T} {u v : T} (hL : IsLineWithEnds L u v) (huv : u ≠ v) {Z : Set T} (hZ : IsClosed Z) (hLZ : L ∩ Z ⊆ {u, v}),
        ∃ D A B, IsClosedDisc D ∧ L ⊆ D ∧ D ∩ Z ⊆ {u, v} ∧ u ∈ discBd D ∧ v ∈ discBd D ∧ discBd D ∩ L ⊆ {u, v} ∧
          D = A ∪ B ∪ L ∧ IsPreconnected A ∧ IsPreconnected B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A L ∧ Disjoint B L ∧ L ⊆ closure A ∧ L ⊆ closure B ∧
          (∃ p : Path u v, range p ⊆ D ∧ ∀ t : unitInterval, 0 < t → t < 1 → p t ∈ A) ∧ (∃ p : Path u v, range p ⊆ D ∧ ∀ t : unitInterval, 0 < t → t < 1 → p t ∈ B)) ∧
    (∀ {T : Type} [TopologicalSpace T] (hT : IsClosedSurface T) {L : Set T} {u v : T} (hL : IsLineWithEnds L u v) (huv : u ≠ v) {Z : Set T} (hZ : IsClosed Z) (hLZ : L ∩ Z ⊆ {u, v}),
        ∃ D A B, IsClosedDisc D ∧ L ⊆ D ∧ D ∩ Z ⊆ {u, v} ∧ u ∈ discBd D ∧ v ∈ discBd D ∧ discBd D ∩ L ⊆ {u, v} ∧
          D = A ∪ B ∪ L ∧ IsPreconnected A ∧ IsPreconnected B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A L ∧ Disjoint B L ∧ L ⊆ closure A ∧ L ⊆ closure B ∧
          (∃ p : Path u v, range p ⊆ D ∧ ∀ t : unitInterval, 0 < t → t < 1 → p t ∈ A) ∧ (∃ p : Path u v, range p ⊆ D ∧ ∀ t : unitInterval, 0 < t → t < 1 → p t ∈ B) ∧
          Disjoint A B ∧ IsPathConnected (A \ discBd D) ∧ IsPathConnected (B \ discBd D)) ∧
    (∀ {a : unitInterval → ℂ} (ha : IsArcMap a),
        ∃ (g : ℂ ≃ₜ ℂ) (θ : unitInterval → ℝ), Continuous θ ∧ StrictMono θ ∧ (∀ t, θ t ∈ Ioo (-Real.pi) Real.pi) ∧
          ∀ t, g (a t) = Complex.exp (θ t * Complex.I)) := by
  exact ⟨_,Iff.rfl⟩

-- Adapted from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
theorem simpleTrace (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → S → S → C(unitInterval,S) → Prop, ∀ U V a b φ,
      q U V a b φ ↔
      ∃ L : List S, L.Nodup ∧
      ∀ r : S → S → C(unitInterval,S) → List S → Prop,
        (∀ v ∈ V, ∀ ψ : C(unitInterval,S), (∀ x, ψ x = v) → r v v ψ [v]) →
        (∀ u v w e (f g h : C(unitInterval,S)) l,
          (e ∈ ed U V ∧ u ∈ V ∧ v ∈ V ∧ closure e ∩ V = {u,v}) →
          (f 0 = u ∧ f 1 = v ∧ Set.range f ⊆ closure e) → r v w g l →
          (∃ t : unitInterval, (0 : ℝ) < t.1 ∧ t.1 < 1 ∧ h 0 = u ∧ h t = v ∧ h 1 = w ∧
            (∀ x : unitInterval, x.1 ≤ t.1 → h x ∈ closure e) ∧
            (∀ x : unitInterval, t.1 ≤ x.1 → h x ∈ Set.range g)) → r u w h (u :: l)) →
        r a b φ L := by
  intro ed
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem vertexForests (S : Type) [TopologicalSpace S] :
    let O := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let bd := {x : S | ¬ ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ O)}
    ∃ q : Set S → Set S → Prop, ∀ U V, q U V ↔
      bd ∩ U ⊆ V ∧ ∀ u L F, (walkData S).choose U V u u L F → L.tail.Nodup ∧ F.Nodup → F.length = 0 := by
  intro O bd
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem movedForests (S : Type) [TopologicalSpace S] :
    let O := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let bd := {x : S | ¬ ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ O)}
    let path := fun (U V : Set S) (s t : S) => ∃ L F, (walkData S).choose U V s t L F ∧ L.Nodup
    let deform := fun (f g : C(unitInterval,S)) => ∃ ψ : C(unitInterval × unitInterval,S),
      (∀ p, ψ p ∈ (univ : Set S)) ∧ (∀ x, ψ (x, 0) = f x) ∧ (∀ x, ψ (x, 1) = g x) ∧
      (∀ y, ψ (0, y) = f 0) ∧ (∀ y, ψ (0, y) = g 0) ∧
      (∀ y, ψ (1, y) = f 1) ∧ (∀ y, ψ (1, y) = g 1)
    ∃ q : Set S → Set S → Set S → Set S → Prop, ∀ U V A B, q U V A B ↔
      ∃ e : S ≃ₜ S, (∀ x ∈ bd, e x = x) ∧
        (vertexForests S).choose (e '' U) (e '' V) ∧ (vertexForests S).choose A B ∧
        (e '' V) ∩ bd = B ∩ bd ∧
        ∀ s ∈ (e '' V) ∩ bd, ∀ t ∈ (e '' V) ∩ bd, s ≠ t →
          (path (e '' U) (e '' V) s t ↔ path A B s t) ∧
          ∀ f g, (simpleTrace S).choose (e '' U) (e '' V) s t f →
            (simpleTrace S).choose A B s t g → deform f g := by
  intro O bd path deform
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem fittingForest (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set S → Set S → Prop, ∀ U V A B, q U V A B ↔
      ∃ X Y, (drawingSets S).choose X Y ∧ (vertexForests S).choose X Y ∧
        (movedForests S).choose A B X Y ∧ Y ⊆ V ∧ ed X Y ⊆ ed U V := by
  intro ed
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem smallForestSize (S : Type) [TopologicalSpace S] :
    let O := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let bd := {x : S | ¬ ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ O)}
    let ed := (cellsOn S).exists.choose
    let val := fun (U V : Set S) (v : S) =>
      let incid := fun e => v ∈ V ∧ (e ∈ ed U V ∨ e ∈ connectedComponentIn (univ \ U) '' (univ \ U)) ∧ v ∈ closure e
      {e ∈ ed U V | incid e ∧ (closure e \ e).ncard = 2}.ncard +
        2 * {e ∈ ed U V | incid e ∧ (closure e \ e).ncard = 1}.ncard
    ∃ q : ℕ → ℕ → ℕ, ∀ k n, q k n = sInf {w : ℕ | ∀ U V A B,
      (drawingSets S).choose U V → (drawingSets S).choose A B →
      (bd ∩ U ⊆ V ∧ V ⊆ bd ∧ ∀ v ∈ V, val U V v = 1) → V.ncard ≤ 2*n →
      (vertexForests S).choose A B → (B ∩ bd).ncard ≤ k →
      ∃ X Y, (drawingSets S).choose X Y ∧ (vertexForests S).choose X Y ∧
        (movedForests S).choose A B X Y ∧ (U ∩ X).Finite ∧ (U ∩ X).ncard ≤ w} := by
  intro O bd ed val
  exact ⟨_,fun _ _ => rfl⟩

theorem sizePredicate (S : Type) [TopologicalSpace S] :
    let O := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let bd := {x : S | ¬ ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ O)}
    let ed := (cellsOn S).exists.choose
    let val := fun (U V : Set S) (v : S) =>
      let incid := fun e => v ∈ V ∧ (e ∈ ed U V ∨ e ∈ connectedComponentIn (univ \ U) '' (univ \ U)) ∧ v ∈ closure e
      {e ∈ ed U V | incid e ∧ (closure e \ e).ncard = 2}.ncard +
        2 * {e ∈ ed U V | incid e ∧ (closure e \ e).ncard = 1}.ncard
    ∃ q : ℕ → ℕ → ℕ → Prop, ∀ k n w, q k n w ↔ ∀ U V A B,
      (drawingSets S).choose U V → (drawingSets S).choose A B →
      (bd ∩ U ⊆ V ∧ V ⊆ bd ∧ ∀ v ∈ V, val U V v = 1) → V.ncard ≤ 2*n →
      (vertexForests S).choose A B → (B ∩ bd).ncard ≤ k →
      ∃ X Y, (drawingSets S).choose X Y ∧ (vertexForests S).choose X Y ∧
        (movedForests S).choose A B X Y ∧ (U ∩ X).Finite ∧ (U ∩ X).ncard ≤ w := by
  intro O bd ed val
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem boundedMatching : ∃ q : Prop, q ↔
    let EuclideanPlane := EuclideanSpace ℝ (Fin 2)
    let ClosedUnitDisc := Metric.closedBall (0 : EuclideanPlane) 1
    let OpenUnitDisc := Metric.ball (0 : EuclideanPlane) 1
    let IsInteriorPoint {S : Type} [TopologicalSpace S] (x : S) : Prop :=
      ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ OpenUnitDisc)
    let IsManifoldPoint {S : Type} [TopologicalSpace S] (x : S) : Prop :=
      ∃ (U : Set S) (V : Set (EuclideanHalfSpace 2)),
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)
    let IsSurface (S : Type) [TopologicalSpace S] : Prop :=
      CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsManifoldPoint x
    ∀ (S : Type) [TopologicalSpace S], IsSurface S → ∀ k n, (sizePredicate S).choose k n ((smallForestSize S).choose k n) := by
  exact ⟨_,Iff.rfl⟩

set_option maxHeartbeats 1800000 in
theorem manyCuffs :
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
    ∀ a b c k g : ℕ, 2 ≤ c → (a,b,c) ≠ (0,0,2) →
    ∀ (S : Type) [TopologicalSpace S] [T1Space S],
      let capped := fun (C X : Set S) =>
        IsCuff C ∧
          (∃ (Y : Type) (_ : TopologicalSpace Y) (j : S → Y) (D : Set Y), cap C Y j D ∧ IsPlanar (j '' X)) ∧
          (∀ (Y : Type) [TopologicalSpace Y] (j : S → Y) (D : Set Y), cap C Y j D → IsPlanar (j '' X))
      let surrounds := fun (X C : Set S) => C ∈ cuffs S ∧ capped C X ∧ ¬ IsPlanar X
      let near := fun X => IsPlanar X ∨ ∃ C ∈ cuffs S, capped C X
      let alpha := fun (U V : Set S) => sInf {n : ℕ | ∃ X : Set S,
        (IsSolid X ∧ IsConnected X ∧ X ∩ U ⊆ V ∧ ¬ near X) ∧ (X ∩ V).ncard = n}
      let bound := sInf {r : ℕ | ∃ a b c : ℕ, Nonempty (S ≃ₜ SurfaceModel a b c) ∧ r = v a b c k}
      IsSurface S → Nonempty (S ≃ₜ SurfaceModel a b c) →
      ∀ U V A B : Set S, (drawingSets S).choose U V → (drawingSets S).choose A B →
      (bd S ∩ U ⊆ V ∧ ∀ C ∈ cuffs S, ∀ F : Set S, F ∩ U ⊆ V → IsOArc F → surrounds F C →
        (V ∩ C).ncard ≤ (V ∩ F).ncard) →
      {C ∈ cuffs S | (V ∩ C).ncard ≤ 1}.ncard = g →
      (V ∩ bd S).ncard ≤ 2 * k - 2 * g → 9 * k * bound < alpha U V →
      (vertexForests S).choose A B → V ∩ bd S = B ∩ bd S →
      (fittingForest S).choose U V A B := by
  intro P centre mirror base
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := arcSystems.choose
def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  boundedMatching.choose
def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  boundedMatching.choose → manyCuffs.choose
def H4 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  boundedMatching.choose → manyCuffs.choose → forestBound.choose ∧ (OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.metricFacts.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.connectDiscs.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 :=
  fun a b c d e f p => d e f p a (b e f p a) (c e f p a (b e f p a))

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

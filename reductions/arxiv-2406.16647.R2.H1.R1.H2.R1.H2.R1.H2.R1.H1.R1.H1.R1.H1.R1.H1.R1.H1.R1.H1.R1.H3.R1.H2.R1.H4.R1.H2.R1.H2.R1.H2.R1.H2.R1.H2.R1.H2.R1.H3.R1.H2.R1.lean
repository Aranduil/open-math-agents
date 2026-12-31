import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Geometry.Manifold.Instances.Real

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
theorem carryPaths (S : Type) [TopologicalSpace S] :
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → S → S → Prop, ∀ U V a b, q U V a b ↔
      ∃ L F, (walkData S).choose U V a b L F ∧ L.Nodup ∧ V = {x | x ∈ L} ∧ E U V = {e | e ∈ F} := by
  intro E
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem slopes (S : Type) [TopologicalSpace S] :
    let E := (cellsOn S).exists.choose
    let disc := fun A : Set S => Nonempty (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ A)
    ∃ q : Set S → Set S → ℕ → (Set S → Set S → Set S) → Prop, ∀ U V n f, q U V n f ↔
      let near := fun A B => (drawingSets S).choose A B ∧ (B ⊆ V ∧ E A B ⊆ E U V)
      let short := fun A B => near A B ∧ (drawnCycles S).choose A B ∧ (E A B).ncard < n
      let together := fun A B C D =>
        let J := (E A B ∪ E C D) ∩ E U V
        let Y := ((B ∪ D) ∩ V) ∪ ⋃ e ∈ J, closure e ∩ V
        (Y ∪ ⋃ e ∈ J, closure e,Y)
      2 ≤ n ∧ (∀ A B, short A B → disc (f A B) ∧ closure (f A B) ∩ closure (univ \ f A B) = A) ∧
      (∀ A B C D, short A B → short C D → A ⊆ f C D → f A B ⊆ f C D) ∧
      ∀ (A B C D X Y : Set S) (a b : S),
        near A B → near C D → near X Y →
        (carryPaths S).choose A B a b → (carryPaths S).choose C D a b → (carryPaths S).choose X Y a b →
        0 < (E A B).ncard → 0 < (E C D).ncard → 0 < (E X Y).ncard →
        B ∩ D = {a,b} → D ∩ Y = {a,b} → Y ∩ B = {a,b} →
        Disjoint (E A B) (E C D) → Disjoint (E C D) (E X Y) → Disjoint (E X Y) (E A B) →
        let P := together C D X Y
        let Q := together X Y A B
        let R := together A B C D
        (E P.1 P.2).ncard < n → (E Q.1 Q.2).ncard < n → (E R.1 R.2).ncard < n →
        (f Q.1 Q.2 ⊆ f P.1 P.2 ∧ f R.1 R.2 ⊆ f P.1 P.2) ∨
        (f P.1 P.2 ⊆ f Q.1 Q.2 ∧ f R.1 R.2 ⊆ f Q.1 Q.2) ∨
        (f P.1 P.2 ⊆ f R.1 R.2 ∧ f Q.1 Q.2 ⊆ f R.1 R.2) := by
  intro E disc
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem alongEdges (S : Type) :
    ∃ q : (ℝ → S) → List (Set S) → List S → ℝ → Prop, ∀ f F L a, q f F L a ↔
      List.rec (motive := fun _ : List (Set S) => List S → ℝ → Prop)
        (fun l s => s = 1 ∧ some (f s) = l.head?)
        (fun e _ r l s => ∃ t, s < t ∧ some (f s) = l.head? ∧ InjOn f (Ioo s t) ∧
          f '' Ioo s t = e ∧ r l.tail t) F L a := by
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem collars (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → S → List S → List (Set S) → Prop, ∀ X u L F, q X u L F ↔
      ∃ h : C(Circle × unitInterval, S),
        InjOn h {p | 0 < p.2} ∧ (∀ p : Circle × unitInterval, 0 < p.2 → h p ∉ X) ∧
        range (fun z : Circle => h (z,0)) = closure X ∩ closure (univ \ X) ∧
        IsOpen (X ∪ h '' {p | p.2 < 1}) ∧
        ((F.length = 0 ∧ ∀ z : Circle, h (z,0) = u) ∨
          (0 < F.length ∧ (alongEdges S).choose (fun t => h (Circle.exp (2*Real.pi*t),0)) F L 0)) := by
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem collarLength (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → Set S → ℕ, ∀ U V X, q U V X =
      sInf {n | ∃ u L F, (walkData S).choose U V u u L F ∧ (collars S).choose X u L F ∧ F.length = n} := by
  exact ⟨_,fun _ _ _ => rfl⟩

theorem contractibleLoops (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Prop, ∀ Z, q Z ↔ IsPathConnected Z ∧
      ∀ φ : C(Circle, S), range φ ⊆ Z → ∃ c ∈ Z, ∃ ψ : C(Circle × unitInterval, S),
        (∀ p, ψ p ∈ Z) ∧ (∀ x, ψ (x,0) = φ x) ∧ ∀ x, ψ (x,1) = c := by
  exact ⟨_,fun _ => Iff.rfl⟩

theorem restraints (S : Type) [TopologicalSpace S] :
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → (Set S → Set S → Set S) → ℕ → Set S → Prop, ∀ U V f n X,
    q U V f n X ↔
      let T := closure X ∩ closure (univ \ X)
      let J := {e | e ∈ E U V ∧ e ⊆ T} ∩ E U V
      let B := ((V ∩ T) ∩ V) ∪ ⋃ e ∈ J, closure e ∩ V
      let A := B ∪ ⋃ e ∈ J, closure e
      X.Nonempty ∧ IsClosed X ∧ (contractibleLoops S).choose X ∧
      (∃ D ⊆ (edgeAtoms S).choose U V, X = ⋃₀ D) ∧ (collarLength S).choose U V X < n ∧
      ¬ (univ \ X ⊆ A ∪ {x | ∃ Y Z, (drawingSets S).choose Y Z ∧ (drawnCycles S).choose Y Z ∧
          (Z ⊆ B ∧ E Y Z ⊆ E A B) ∧ x ∈ f Y Z}) := by
  intro E
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

open Classical in
theorem slopeFacts :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      (sealedSurface S).choose → ∀ U V, (drawingSets S).choose U V →
      let E := (cellsOn S).exists.choose U V
      let A := (edgeAtoms S).choose U V
      let R := connectedComponentIn (univ \ U) '' (univ \ U)
      let L := (collarLength S).choose U V
      (∀ X, IsClosed X → (∃ D ⊆ A, X = ⋃₀ D) → (contractibleLoops S).choose X →
        X.Nonempty → X ≠ univ → IsConnected Xᶜ ∧
          ∃ u l F, (walkData S).choose U V u u l F ∧ (collars S).choose X u l F ∧
          ∀ e ∈ E, F.count e = if (e ∩ frontier X).Nonempty then
            (if (e ∩ interior (Xᶜ ∪ e)).Nonempty then 2 else 1) else 0) ∧
      ∀ n f, (slopes S).choose U V n f →
        let P := (restraints S).choose U V f n
        (∀ X Y Z, P X → P Y → P Z → X ∪ Y ∪ Z ≠ univ) ∧
        (∀ u l F, (walkData S).choose U V u u l F → F.length < n →
          P ((innerRegions S).choose f U V l F) ∧ L ((innerRegions S).choose f U V l F) ≤ F.length) ∧
        (∀ c k, let Z := ⋃ X ∈ {X | P X ∧ L X ≤ k ∧ c ∈ X}, X
                Z.Nonempty → (contractibleLoops S).choose Z) ∧
        (∀ c, ∃ r ∈ R, ∀ X, P X → ¬ (c ∈ X ∧ r ⊆ X)) ∧
        ∀ (a b : S) (X : Set S), P X → a ∈ X → b ∈ X →
          (∀ Y, P Y → X ⊆ Y → ¬ L Y < L X) →
          ∃ Y, Y ⊆ X ∧ P Y ∧ a ∈ Y ∧ b ∈ Y ∧ ∀ Z, P Z → a ∈ Z → b ∈ Z → L Y ≤ L Z := by
  exact ⟨_,Iff.rfl⟩
set_option maxHeartbeats 1800000 in
theorem modelCuffs :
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


    ∀ a b c, let F := {x : SurfaceModel a b c | ¬ ∃ U : Set (SurfaceModel a b c), IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ OpenUnitDisc)}
    ((connectedComponentIn F) '' F).ncard = c := by
  intro P centre mirror base
  exact ⟨_,Iff.rfl⟩
theorem cutLines :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      let P := EuclideanSpace ℝ (Fin 2)
      let B := fun (X : Type) [TopologicalSpace X] =>
        {x : X | ¬ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Metric.ball (0 : P) 1)}
      let surf := fun (X : Type) [TopologicalSpace X] =>
        CompactSpace X ∧ T2Space X ∧ ∀ x : X, ∃ V : Set X, ∃ W : Set (EuclideanHalfSpace 2),
          IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ Nonempty (V ≃ₜ W)
      let line := fun {X : Type} [TopologicalSpace X] (L : Set X) (u v : X) =>
        ∃ f : unitInterval ≃ₜ L, (f 0).1 = u ∧ (f 1).1 = v
      surf S → ∀ (N : Set S) (E A L : Set (Set S)), N.Finite → E.Finite →
      (∀ e ∈ E, ∃ u v, u ≠ v ∧ line e u v ∧ e ∩ N = {u,v}) →
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → e ∩ f ⊆ N) → (∀ e ∈ E, e ∩ B S ⊆ N) → N ⊆ ⋃₀ E →
      A.Finite → L.Finite → (∀ r ∈ A, Nonempty (Circle ≃ₜ r)) →
      (connectedComponentIn (B S)) '' B S ⊆ A →
      (∀ l ∈ L, ∃ s t, s ≠ t ∧ line l s t ∧ s ∈ ⋃₀ A ∧ t ∈ ⋃₀ A) → B S ∪ ⋃₀ E = ⋃₀ A ∪ ⋃₀ L →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (ψ : Y → S), surf Y ∧ Continuous ψ ∧
        Surjective ψ ∧ InjOn ψ (ψ ⁻¹' (⋃₀ E)ᶜ) ∧ (∀ x, (ψ ⁻¹' {x}).Finite) ∧ ψ ⁻¹' (⋃₀ E) ⊆ B Y ∧
        ∀ e ∈ E, ∀ Q ⊆ e \ N, IsCompact Q → ∃ Z ⊆ e, Q ⊆ Z ∧ ∃ u v X W,
          ∃ x y z t, line X x y ∧ line W z t ∧ Disjoint X W ∧ X ∪ W = ψ ⁻¹' Z ∧ BijOn ψ X Z ∧
            BijOn ψ W Z ∧ ψ x = u ∧ ψ z = u ∧ ψ y = v ∧ ψ t = v := by
  exact ⟨_,Iff.rfl⟩

theorem capEquality :
    ∃ q : Prop, q ↔ ∀ (X Y S T : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace S] [TopologicalSpace T],
      let B := fun (Z : Type) [TopologicalSpace Z] =>
        {x : Z | ¬ ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
      let surf := fun (Z : Type) [TopologicalSpace Z] =>
        CompactSpace Z ∧ T2Space Z ∧ ∀ x : Z, ∃ V : Set Z, ∃ W : Set (EuclideanHalfSpace 2),
          IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ Nonempty (V ≃ₜ W)
      surf X → ConnectedSpace X → surf Y → ConnectedSpace Y →
      (∃ f D, (filledCuffs X S).choose f D) → (∃ f D, (filledCuffs Y T).choose f D) →
      Nonempty (S ≃ₜ T) → ((connectedComponentIn (B X)) '' B X).ncard =
        ((connectedComponentIn (B Y)) '' B Y).ncard → Nonempty (X ≃ₜ Y) := by
  exact ⟨_,Iff.rfl⟩

theorem bridgedDiscs :
    ∃ q : Prop, q ↔ ∀ (T : Type) [TopologicalSpace T] [T2Space T] [ConnectedSpace T],
      let P := EuclideanSpace ℝ (Fin 2)
      let inside := fun {X : Type} [TopologicalSpace X] (x : X) =>
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Metric.ball (0 : P) 1)
      let rim := fun D : Set T => Subtype.val '' {x : D | ¬ inside x}
      (CompactSpace T ∧ T2Space T ∧ ∀ x : T, inside x) →
      ∀ D K L : Set T, Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ D) →
      Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ K) → Disjoint D K →
      ∀ a b : T, a ∈ rim D → b ∈ rim K → (∃ f : unitInterval ≃ₜ L, (f 0).1 = a ∧ (f 1).1 = b) →
      L ∩ D = {a} → L ∩ K = {b} → ∀ c : C(T,T), InjOn c (D ∪ L ∪ K) →
        ∃ (Y : Type) (_ : TopologicalSpace Y) (e : OpenPartialHomeomorph T Y) (F : Set Y),
        (CompactSpace Y ∧ T2Space Y ∧ ∀ x : Y, inside x) ∧ Nonempty (Y ≃ₜ T) ∧ F.Finite ∧ F.ncard ≤ 1 ∧
          e.source = (c '' (D ∪ L ∪ K))ᶜ ∧ e.target = Fᶜ := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → arcSystems.choose →
  cutLines.choose ∧ modelCuffs.choose ∧ capEquality.choose ∧ bridgedDiscs.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → slopeFacts.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  turnLinear.choose → metricFacts.choose → connectDiscs.choose → featureCover.choose →
  poleGrowth.choose → orderGrowth.choose → radialRanks.choose → placement.choose →
  cutLines.choose → modelCuffs.choose → capEquality.choose → bridgedDiscs.choose → slopeFacts.choose →
  OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  fun a b c e f p x g m d k i j v z => by
    obtain ⟨o,q,r,s⟩ := a e f x
    exact c e f p x g m d k i j v z o q r s (b e f)
end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

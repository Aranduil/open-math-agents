import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → slopeFacts.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → widePaths.choose → transactionBound.choose → uncrossed.choose → acrossRing.choose →
  manyRings.choose → slopeFacts.choose → addHorn.choose ∧ addHair.choose ∧ spanOrSplit.choose

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 :=
  fun a b e f m d x w t u c l => b e f m d x w t u c l (a e f)

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1

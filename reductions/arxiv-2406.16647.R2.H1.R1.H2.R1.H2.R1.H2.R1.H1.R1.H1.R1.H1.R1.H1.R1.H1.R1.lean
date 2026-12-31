import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Adapted from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
theorem walkData (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → S → S → List S → List (Set S) → Prop, ∀ U V a b L F,
      q U V a b L F ↔
        ∀ r : S → S → List S → List (Set S) → Prop, (∀ v ∈ V, r v v [v] []) →
          (∀ u v w e l f, (e ∈ ed U V ∧ u ∈ V ∧ v ∈ V ∧ closure e ∩ V = {u,v}) →
            r v w l f → r u w (u :: l) (e :: f)) → r a b L F := by
  intro ed
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem drawnCycles (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Prop, ∀ U V, q U V ↔
      ∃ u L F, (walkData S).choose U V u u L F ∧ L.tail.Nodup ∧ F.Nodup ∧ 0 < F.length ∧
        V = {x | x ∈ L} ∧ ed U V = {e | e ∈ F} := by
  intro ed
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem preRadial (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    let reg := fun U : Set S => (connectedComponentIn (univ \ U)) '' (univ \ U)
    let disc := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ∃ q : Set S → Set S → Set S → Set S → Prop, ∀ U V A B, q U V A B ↔
      U ∩ A = V ∧ V ⊆ B ∧
      (∀ r ∈ reg U, ∃! w, w ∈ r ∧ w ∈ B) ∧
      (∀ w ∈ B \ V, ∃ r ∈ reg U, w ∈ r) ∧
      (∀ e ∈ ed A B, ∃ v ∈ V, ∃ w ∈ B \ V, closure e ∩ B = {v,w}) ∧
      (∀ e ∈ ed A B, ∀ f ∈ ed A B, e ≠ f → ∀ v ∈ V, ∀ r ∈ reg U, ∀ w ∈ r ∩ B,
        closure e ∩ B = {v,w} → closure f ∩ B = {v,w} →
        ¬ ∃ D : Set S, Nonempty (disc ≃ₜ D) ∧ D ⊆ r ∪ {v} ∧
          closure D ∩ closure (univ \ D) = closure e ∪ closure f) := by
  intro ed reg disc
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem radialOn (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    let reg := fun U : Set S => (connectedComponentIn (univ \ U)) '' (univ \ U)
    let disc := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    ∃ q : Set S → Set S → Set S → Set S → Prop, ∀ U V A B, q U V A B ↔
      (ConnectedSpace S ∧ ∀ r ∈ reg U, IsOpen r ∧ Nonempty (disc ≃ₜ r)) ∧
      (preRadial S).choose U V A B ∧
        ∀ X Y, (drawingSets S).choose X Y → (preRadial S).choose U V X Y →
          (B ⊆ Y ∧ ed A B ⊆ ed X Y) → (Y ⊆ B ∧ ed X Y ⊆ ed A B) := by
  intro ed reg disc
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem innerRegions (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    ∃ q : (Set S → Set S → Set S) → Set S → Set S → List S → List (Set S) → Set S,
      ∀ f U V L F x, x ∈ q f U V L F ↔
        let J := {e | e ∈ F} ∩ ed U V
        let A := ({v | v ∈ L} ∩ V) ∪ ⋃ e ∈ J, closure e ∩ V
        let B := A ∪ ⋃ e ∈ J, closure e
        x ∈ B ∨ ∃ X Y, (drawingSets S).choose X Y ∧ (drawnCycles S).choose X Y ∧
          (Y ⊆ A ∧ ed X Y ⊆ ed B A) ∧ x ∈ f X Y := by
  intro ed
  exact ⟨fun f U V L F => {x |
    let J := {e | e ∈ F} ∩ ed U V
    let A := ({v | v ∈ L} ∩ V) ∪ ⋃ e ∈ J, closure e ∩ V
    let B := A ∪ ⋃ e ∈ J, closure e
    x ∈ B ∨ ∃ X Y, (drawingSets S).choose X Y ∧ (drawnCycles S).choose X Y ∧
      (Y ⊆ A ∧ ed X Y ⊆ ed B A) ∧ x ∈ f X Y},fun _ _ _ _ _ _ => Iff.rfl⟩

theorem edgeAtoms (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → Set (Set S), ∀ U V, q U V =
      (fun v : S => ({v} : Set S)) '' V ∪ (cellsOn S).exists.choose U V ∪
      (connectedComponentIn (univ \ U)) '' (univ \ U) := by
  exact ⟨_,fun _ _ => rfl⟩

theorem corresponding (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    let reg := fun U : Set S => (connectedComponentIn (univ \ U)) '' (univ \ U)
    let atoms := (edgeAtoms S).choose
    ∃ q : Set S → Set S → Set S → Set S → Set S → Set S → Prop, ∀ U V A B x y, q U V A B x y ↔
      x ∈ atoms U V ∧ y ∈ atoms A B ∧ ((∃ v ∈ V, x = {v} ∧ y = {v}) ∨
        (x ∈ ed U V ∧ y ∈ reg A ∧ x ⊆ y) ∨ (x ∈ reg U ∧ ∃ v ∈ B ∩ x, y = {v})) := by
  intro ed reg atoms
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem distancesIn (S : Type) [TopologicalSpace S] :
    let cor := (corresponding S).choose
    let inside := (innerRegions S).choose
    ∃ q : Set S → Set S → Set S → Set S → (Set S → Set S → Set S) →
        ℕ → Set S → Set S → (ℕ → Prop) → Prop, ∀ U V A B f n x y r, q U V A B f n x y r ↔
      ∃ u L F a b, (walkData S).choose A B u u L F ∧ cor U V A B x a ∧ cor U V A B y b ∧
        F.length < 2*n ∧ r F.length ∧ a ⊆ inside f A B L F ∧ b ⊆ inside f A B L F := by
  intro cor inside
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

open Classical in
theorem metricOn (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → Set S → Set S → (Set S → Set S → Set S) →
        ℕ → Set S → Set S → ℕ, ∀ U V A B f n x y, q U V A B f n x y =
      let d := (distancesIn S).choose U V A B f n x y
      if x = y then 0 else if d (fun _ => True) then sInf {k : ℕ | d (fun l => l = 2*k)} else n := by
  exact ⟨_,fun _ _ _ _ _ _ _ _ => rfl⟩

theorem slopesOn (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let ed := (cellsOn S).exists.choose
    let disc := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ∃ q : Set S → Set S → Set S → Set S → ℕ → Set (R × R) → (Set S → Set S → Set S) → Prop,
      ∀ U V A B n T f, q U V A B n T f ↔
      let trim := fun (D : Set S) =>
        (V ∩ D,{e | e ∈ ed U V ∧ e ⊆ D},
          fun (e : Set S) (x : S) => (e ∈ ed U V ∧ x ∈ V ∧ x ∈ closure e) ∧ e ⊆ D ∧ x ∈ D)
      ∀ X Y, (drawingSets S).choose X Y → (drawnCycles S).choose X Y →
        (Y ⊆ B ∧ ed X Y ⊆ ed A B) → (ed X Y).ncard < 2*n →
        let D := f X Y
        Nonempty (disc ≃ₜ D) ∧ closure D ∩ closure (univ \ D) = X ∧
          ∃ P Q : R, P.1 = trim D ∧ Q.1 = trim (closure (univ \ D)) ∧ (P,Q) ∈ T := by
  intro R ed disc
  exact ⟨_,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem drawingTangle (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let ed := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → ℕ → Set (R × R) → Prop, ∀ U V n T, q U V n T ↔
      (respectfulRegions S).choose U V n T ∧
        ∃ H : R, H.val = (V, ed U V, fun e v => e ∈ ed U V ∧ v ∈ V ∧ v ∈ closure e) ∧
          (tanglesOn S (Set S)).exists.choose H n T := by
  intro R ed
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem tangleDistances (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let atoms := (edgeAtoms S).choose
    ∃ q : Set S → Set S → ℕ → Set (R × R) → (Set S → Set S → ℕ) → Prop,
      ∀ U V n T d, q U V n T d ↔
      (drawingTangle S).choose U V n T ∧
        ∃ A B f, (drawingSets S).choose A B ∧ (radialOn S).choose U V A B ∧
          (slopesOn S).choose U V A B n T f ∧
          ∀ x ∈ atoms U V, ∀ y ∈ atoms U V, d x y = (metricOn S).choose U V A B f n x y := by
  intro R atoms
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem connectingSets (S : Type) [TopologicalSpace S] (p : ℕ) :
    let ed := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set S → (Fin p → Set S) → Prop, ∀ U V Z D, q U V Z D ↔
      ∃ A B : Fin p → Set S, (∀ i, (drawingSets S).choose (A i) (B i)) ∧
        (∀ i, B i ⊆ V ∧ ed (A i) (B i) ⊆ ed U V) ∧
        (∀ i, ∀ a ∈ B i, ∀ b ∈ B i, ∃ L F, (walkData S).choose (A i) (B i) a b L F) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, B i ∩ Z = D i := by
  intro ed
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem freeVertices (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    ∃ q : Set α → Set (D × D) → ℕ → Set α → Prop, ∀ V T n X, q V T n X ↔
      X ⊆ V ∧ X.ncard ≤ n ∧ ∀ A B : D, (A,B) ∈ T → X ⊆ A.1.1 →
        X.ncard ≤ (A.1.1 ∩ B.1.1).ncard := by
  intro D
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem connectDiscs :
    let P := EuclideanSpace ℝ (Fin 2)
    let C := Metric.closedBall (0 : P) 1
    let bd := fun (X : Type) [TopologicalSpace X] => {x : X | ¬ ∃ U : Set X, IsOpen U ∧
      x ∈ U ∧ Nonempty (U ≃ₜ ↥(Metric.ball (0 : P) 1))}
    ∃ q : Prop, q ↔
      ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
        (sealedSurface S).choose → ∀ t z : ℕ, ∃ m : ℕ, 1 ≤ m ∧
        let R := ↥(finiteIncidences S (Set S)).exists.choose
        let reg := fun U : Set S => (connectedComponentIn (univ \ U)) '' (univ \ U)
        ∀ (D : Fin t → Set S) (U V : Set S) (n : ℕ) (T : Set (R × R))
          (d : Set S → Set S → ℕ) (p : ℕ) (Z : Fin p → Set S),
          let B := fun i => Subtype.val '' bd (D i)
          let X := ⋃ i, V ∩ B i
          (drawingSets S).choose U V →
          (∀ i, Nonempty (C ≃ₜ ↥(D i)) ∧ U ∩ D i = V ∩ B i) →
          Pairwise (fun i j => Disjoint (D i) (D j)) → X.ncard ≤ z →
          (⋃ j, Z j) = X → (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) →
          (∃ W : Fin p → Set S, (∀ i, Nonempty (C ≃ₜ ↥(W i))) ∧
            (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ j, W j ∩ ⋃ i, D i = Z j) →
          m ≤ n → (tangleDistances S).choose U V n T d →
          (∀ i j, i ≠ j → ∀ r ∈ reg U, (r ∩ D i).Nonempty →
            ∀ s ∈ reg U, (s ∩ D j).Nonempty → m ≤ d r s) →
          (∀ i, (freeVertices S (Set S)).choose V T n (V ∩ B i)) →
          (connectingSets S p).choose U V X Z := by
  intro P C bd
  exact ⟨_,Iff.rfl⟩

theorem metricFacts :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (U V : Set S) (θ : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ),
        let A := (edgeAtoms S).choose U V
        let E := (cellsOn S).exists.choose U V
        let F := (connectedComponentIn (univ \ U)) '' (univ \ U)
        (drawingSets S).choose U V → (sealedSurface S).choose → ConnectedSpace S →
        (tangleDistances S).choose U V θ T d →
        (∀ σ : S, ∃! a : Set S, a ∈ A ∧ σ ∈ a) ∧
        (∀ a ∈ A, d a a = 0) ∧
        (∀ a ∈ A, ∀ b ∈ A, d a b ≤ θ) ∧
        (∀ a ∈ A, ∀ b ∈ A, d a b = d b a) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, d a c ≤ d a b + d b c) ∧
        (E.Nonempty → ∀ v ∈ V, ∀ r ∈ F, v ∈ closure r → d {v} r ≤ 1) ∧
        (∀ v ∈ V, ∀ e ∈ E, v ∈ closure e → d {v} e ≤ 2) := by
  exact ⟨_,Iff.rfl⟩

open unitInterval
theorem boundaryDiscs :
    ∃ p : Prop, p ↔
  ∀ (S : Type) [TopologicalSpace S] (Z F : Set S),
  let P := EuclideanSpace ℝ (Fin 2)
  let B := fun (T : Type) [TopologicalSpace T] =>
    {x : T | ¬ ∃ A : Set T, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
  let closed := fun D : Set S => Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ D)
  let bd := fun D : Set S => Subtype.val '' (B D)
  let N := ∃ φ : Circle ≃ₜ F, ∃ c ∈ Z, ∃ ψ : C(Circle × unitInterval, S),
    (∀ p, ψ p ∈ Z) ∧ (∀ x, ψ (x, 0) = (φ x).1) ∧ (∀ x, ψ (x, 1) = c)
  (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ A : Set S, ∃ D : Set (EuclideanHalfSpace 2),
    IsOpen A ∧ IsOpen D ∧ x ∈ A ∧ Nonempty (A ≃ₜ D)) → ConnectedSpace S →
    Nonempty (Circle ≃ₜ F) → F ⊆ Z → Disjoint F (B S) →
    (N → ∃ D : Set S, D ⊆ Z ∧ closed D ∧ bd D = F) ∧
    ((∃ D : Set S, D ⊆ Z ∧ closed D ∧ F ⊆ D) → N) ∧
    (∀ D E : Set S, closed D → closed E → bd D = F → bd E = F → ¬ Nonempty (S ≃ₜ OnePoint P) → D = E) := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose ∧ metricFacts.choose ∧ connectDiscs.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → (metricFacts.choose ∧ connectDiscs.choose) →
  spanAlternatives.choose ∧ spanForces.choose

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := fun a b e f => by
  have h := boundaryDiscs.choose_spec.mpr (OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.boundaryBase.choose_spec.mp e)
  exact ⟨(a h f).1,b h f (a h f).2⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

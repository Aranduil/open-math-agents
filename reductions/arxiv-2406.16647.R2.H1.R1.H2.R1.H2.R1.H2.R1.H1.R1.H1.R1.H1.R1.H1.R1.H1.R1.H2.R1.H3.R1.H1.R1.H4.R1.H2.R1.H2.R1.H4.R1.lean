import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
theorem erasePoints (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → Set S → Set S × Set S, ∀ U V X, q U V X =
      let E := (cellsOn S).exists.choose U V
      let J := {e ∈ E | Disjoint (closure e ∩ V) X} ∩ E
      let Y := ((V \ X) ∩ V) ∪ ⋃ e ∈ J, closure e ∩ V
      (Y ∪ ⋃ e ∈ J, closure e,Y) := by
  exact ⟨_,fun _ _ _ => rfl⟩

theorem eraseSides (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set (R × R) → Set S → ℕ → Set (R × R),
      ∀ U V T X n Z, Z ∈ q U V T X n ↔
        ∃ H : R, H.val = (V,E U V,fun e v => e ∈ E U V ∧ v ∈ V ∧ v ∈ closure e) ∧
          Z ∈ (deleteTangles S (Set S)).choose H T X n := by
  intro R E
  exact ⟨fun U V T X n => {Z | ∃ H : R,
    H.val = (V,E U V,fun e v => e ∈ E U V ∧ v ∈ V ∧ v ∈ closure e) ∧
    Z ∈ (deleteTangles S (Set S)).choose H T X n},fun _ _ _ _ _ _ => Iff.rfl⟩

theorem representative (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → ℕ → Prop, ∀ U V n, q U V n ↔
      ConnectedSpace S ∧ ∀ F : Set S, Nonempty (Circle ≃ₜ F) → F ∩ U ⊆ V → (F ∩ V).ncard < n →
      ∃ φ : Circle ≃ₜ F, ∃ c ∈ (univ : Set S), ∃ ψ : C(Circle × unitInterval,S),
        (∀ p, ψ p ∈ (univ : Set S)) ∧ (∀ x, ψ (x,0) = (φ x).1) ∧ (∀ x, ψ (x,1) = c) := by
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem afterDeletion :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      (sealedSurface S).choose → ∀ (U V : Set S) (n : ℕ) (T : Set (R × R)) (v : S),
        let Z := (erasePoints S).choose U V {v}
        (drawingSets S).choose U V → 2 ≤ n → (drawingTangle S).choose U V n T → v ∈ V →
        (isCellular S).choose Z.1 → (representative S).choose Z.1 Z.2 (n-1) →
        (drawingTangle S).choose Z.1 Z.2 (n-1) ((eraseSides S).choose U V T {v} n) := by
  exact ⟨_,Iff.rfl⟩
theorem diskSide (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set S → Set (R × R) → Prop, ∀ U V D T, q U V D T ↔
      let trim := fun (X : Set S) =>
        (V ∩ X,{e | e ∈ E U V ∧ e ⊆ X},
          fun (e : Set S) (x : S) => (e ∈ E U V ∧ x ∈ V ∧ x ∈ closure e) ∧ e ⊆ X ∧ x ∈ X)
      ∃ A B : R, A.1 = trim D ∧ B.1 = trim (closure (univ \ D)) ∧ (A,B) ∈ T := by
  intro R E
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem narrowSides (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set (R × R) → Set (R × R), ∀ U V T X Y, (X,Y) ∈ q U V T ↔
      let trim := fun (A : R) => (A.val.1 ∩ V,A.val.2.1 ∩ E U V,
        fun e v => A.val.2.2 e v ∧ e ∈ E U V ∧ v ∈ V ∧ v ∈ closure e)
      ∃ A B : R, (A,B) ∈ T ∧ X.val = trim A ∧ Y.val = trim B := by
  intro R E
  let trim := fun (U V : Set S) (A : R) => (A.val.1 ∩ V,A.val.2.1 ∩ E U V,
    fun e v => A.val.2.2 e v ∧ e ∈ E U V ∧ v ∈ V ∧ v ∈ closure e)
  exact ⟨fun U V T => {p | ∃ A B : R, (A,B) ∈ T ∧ p.1.val = trim U V A ∧ p.2.val = trim U V B},
    fun _ _ _ _ _ => Iff.rfl⟩

theorem singleContact :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let reg := fun U : Set S => (connectedComponentIn (univ \ U)) '' (univ \ U)
      (sealedSurface S).choose → ∀ (U V : Set S) (n : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ)
        (D F r : Set S) (v : S),
        let Z := (subChart S).choose U V (closure (univ \ D))
        let A := (edgeAtoms S).choose U V
        let B := (edgeAtoms S).choose Z.1 Z.2
        (drawingSets S).choose U V → 2 ≤ n → (tangleDistances S).choose U V n T d →
        Nonempty (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ D) →
        closure D ∩ closure (univ \ D) = F → F ∩ U ⊆ V → F ∩ V = {v} →
        r ∈ reg U → F \ {v} ⊆ r → (diskSide S).choose U V D T →
        (isCellular S).choose Z.1 ∧ (∀ a ∈ A \ B, d a {v} ≤ 1) ∧
        ∃ (e : Set S → Set S → ℕ) (s : Set S),
          (tangleDistances S).choose Z.1 Z.2 n ((narrowSides S).choose Z.1 Z.2 T) e ∧
          s ∈ reg Z.1 ∧ r ⊆ s ∧
          (∀ a ∈ A ∩ B, ∀ b ∈ A ∩ B, d a b ≤ e a b) ∧ (∀ a ∈ A ∩ B, d a r ≤ e a s) := by
  exact ⟨_,Iff.rfl⟩
theorem sameDistance (S : Type) [TopologicalSpace S] :
    let A := (edgeAtoms S).choose
    let c := (corresponding S).choose
    ∃ q : Set S → Set S → Set S → Set S → Set S → Set S → (Set S → Set S → Set S) → ℕ →
      (Set S → Set S → ℕ) → Prop, ∀ U V X Y M N f n d, q U V X Y M N f n d ↔
      ∀ a ∈ A U V, ∀ b ∈ A U V, ∀ x ∈ A X Y, ∀ y ∈ A X Y,
        (a = b ↔ x = y) →
        (∀ z, c U V M N a z ↔ c X Y M N x z) → (∀ z, c U V M N b z ↔ c X Y M N y z) →
        d x y = (metricOn S).choose U V M N f n a b := by
  intro A c
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem dualTransfer :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      (sealedSurface S).choose → ∀ (U V X Y M N : Set S) (f : Set S → Set S → Set S) (n : ℕ) (T : Set (R × R)),
        (drawingSets S).choose U V → (drawingSets S).choose X Y → (drawingSets S).choose M N →
        3 ≤ n → (drawingTangle S).choose U V n T → ((cellsOn S).exists.choose X Y).Nonempty →
        (radialOn S).choose U V M N → (radialOn S).choose X Y M N → (slopesOn S).choose U V M N n T f →
        ∃ W d, (tangleDistances S).choose X Y n W d ∧ (slopesOn S).choose X Y M N n W f ∧
          (∀ a ∈ (edgeAtoms S).choose X Y, ∀ b ∈ (edgeAtoms S).choose X Y,
            d a b = (metricOn S).choose X Y M N f n a b) ∧
          (sameDistance S).choose U V X Y M N f n d := by
  exact ⟨_,Iff.rfl⟩

theorem dualSmall :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      (sealedSurface S).choose → ∀ (U V X Y M N : Set S) (v : S) (T : Set (R × R)) (f : Set S → Set S → Set S),
        let Z := (erasePoints S).choose U V {v}
        let P := (eraseSides S).choose U V T {v} 3
        (drawingSets S).choose U V → (drawingSets S).choose X Y → (drawingSets S).choose M N →
        (drawingSide S).choose U V 3 T → v ∈ V → (respectsCuts S).choose Z.1 Z.2 2 P →
        (radialOn S).choose Z.1 Z.2 M N → (radialOn S).choose X Y M N →
        (slopesOn S).choose Z.1 Z.2 M N 2 P f →
        ((cellsOn S).exists.choose Z.1 Z.2).Nonempty → ((cellsOn S).exists.choose X Y).Nonempty →
        ∃ W d, (tangleDistances S).choose X Y 2 W d ∧ (sameDistance S).choose Z.1 Z.2 X Y M N f 2 d := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → afterDeletion.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → singleContact.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → dualTransfer.choose ∧ dualSmall.choose

def H4 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → widePaths.choose → transactionBound.choose → uncrossed.choose → acrossRing.choose →
  manyRings.choose → slopeFacts.choose → metricRestriction.choose → excision.choose →
  distantStrip.choose → handleBound.choose → crosscapBound.choose → separatedPath.choose → independentEyes.choose →
  afterDeletion.choose → singleContact.choose → dualTransfer.choose → dualSmall.choose →
  addHorn.choose ∧ addHair.choose ∧ spanOrSplit.choose

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 :=
  fun a b c g e f m d x w t u i l z j k p q r s h =>
    g e f m d x w t u i l z j k p q r s h (a e f) (b e f) (c e f).1 (c e f).2

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1

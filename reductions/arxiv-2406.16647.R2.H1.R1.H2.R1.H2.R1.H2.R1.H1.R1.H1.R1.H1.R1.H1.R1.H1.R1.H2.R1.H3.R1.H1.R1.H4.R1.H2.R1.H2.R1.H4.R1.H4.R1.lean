import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
theorem contractedStar (S : Type) [TopologicalSpace S] :
    let P := EuclideanSpace ℝ (Fin 2)
    let bd := fun (X : Type) [TopologicalSpace X] => {x : X | ¬ ∃ U : Set X, IsOpen U ∧
      x ∈ U ∧ Nonempty (U ≃ₜ ↥(Metric.ball (0 : P) 1))}
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → S → Set S → Set S → C(S,S) → Set S → Set S → Set S → Set S → Prop,
      ∀ U V v r D f X Y L M, q U V v r D f X Y L M ↔
        let Z := {v} ∪ ⋃ e ∈ {e ∈ E U V | v ∈ closure e}, closure e
        Nonempty (↥(Metric.closedBall (0 : P) 1) ≃ₜ D) ∧ D ⊆ r ∧
        (∀ x ∉ D \ (Subtype.val '' bd D), f x = x) ∧ (∀ x ∈ Z, f x = v) ∧
        (∀ x y, f x = f y ↔ x = y ∨ x ∈ Z ∧ y ∈ Z) ∧
        X = f '' U ∧ Y = f '' V ∧ (M ⊆ Y ∧ E L M ⊆ E X Y) ∧ M = Y := by
  intro P bd E
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem starBound :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let E := (cellsOn S).exists.choose
      let A := (edgeAtoms S).choose
      (sealedSurface S).choose → ∀ (U V M N : Set S) (n : ℕ) (T : Set (R × R))
        (g : Set S → Set S → Set S) (v : S) (r : Set S),
        let Z := (erasePoints S).choose U V {v}
        let W := (eraseSides S).choose U V T {v} n
        let link := fun e x y => e ∈ E M N ∧ x ∈ N ∧ y ∈ N ∧ closure e ∩ N = {x,y}
        (drawingSets S).choose U V → (drawingSets S).choose M N → 2 ≤ n → (drawingTangle S).choose U V n T →
        (slopesOn S).choose U V M N n T g → (radialOn S).choose U V M N → (E U V).Nonempty →
        v ∈ V → (isCellular S).choose Z.1 → (E Z.1 Z.2).Nonempty →
        (∀ e ∈ E M N, ∀ h ∈ E M N, ∀ u, link e v u → link h v u → e = h) →
        r ∈ (connectedComponentIn (univ \ Z.1)) '' (univ \ Z.1) → v ∈ r →
        ∃ (D : Set S) (f : C(S,S)) (X Y L B : Set S) (g' : Set S → Set S → Set S),
          let d := (metricOn S).choose U V M N g n
          let d' := (metricOn S).choose Z.1 Z.2 L B g' (n-1)
          (drawingSets S).choose X Y ∧ (drawingSets S).choose L B ∧
          (contractedStar S).choose M N v r D f X Y L B ∧ (radialOn S).choose Z.1 Z.2 L B ∧
          (slopesOn S).choose Z.1 Z.2 L B (n-1) W g' ∧
          (tangleDistances S).choose Z.1 Z.2 (n-1) W d' ∧ v ∈ B ∧
          (∀ a ∈ A U V ∩ A Z.1 Z.2, ∀ b ∈ A U V ∩ A Z.1 Z.2, d a b ≤ d' a b + 2) ∧
          (∀ a ∈ A U V ∩ A Z.1 Z.2, d a {v} ≤ d' a r + 1) := by
  exact ⟨_,Iff.rfl⟩

theorem oneVertex :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let E := (cellsOn S).exists.choose
      let A := (edgeAtoms S).choose
      (sealedSurface S).choose → ∀ (U V : Set S) (n : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ) (v : S),
        let Z := (erasePoints S).choose U V {v}
        (drawingSets S).choose U V → 2 ≤ n → (tangleDistances S).choose U V n T d → v ∈ V →
        (isCellular S).choose Z.1 →
        ∃ (X Y : Set S) (W : Set (R × R)) (e : Set S → Set S → ℕ) (r : Set S),
          (drawingSets S).choose X Y ∧ (Y ⊆ Z.2 ∧ E X Y ⊆ E Z.1 Z.2) ∧
          X ∈ (connectedComponentIn Z.1) '' Z.1 ∧
          (tangleDistances S).choose X Y (n-1) W e ∧
          r ∈ (connectedComponentIn (univ \ X)) '' (univ \ X) ∧ v ∈ r ∧ U ⊆ X ∪ r ∧
          (∀ a ∈ A U V ∩ A X Y, ∀ b ∈ A U V ∩ A X Y, d a b - 2 ≤ e a b) ∧
          (∀ a ∈ A U V ∩ A X Y, d a {v} - 1 ≤ e a r) ∧
          (∀ a ∈ A U V, a ⊆ r → d a {v} ≤ 2) := by
  exact ⟨_,Iff.rfl⟩
theorem dropRegion :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let E := (cellsOn S).exists.choose
      let A := (edgeAtoms S).choose
      let reg := fun U : Set S => (connectedComponentIn (univ \ U)) '' (univ \ U)
      (sealedSurface S).choose → ∀ (U V : Set S) (n : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ) (r : Set S),
        let Z := (erasePoints S).choose U V {v ∈ V | v ∈ closure r}
        (drawingSets S).choose U V → 3 ≤ n → (tangleDistances S).choose U V n T d → r ∈ reg U →
        ∃ (X Y : Set S) (W : Set (R × R)) (e : Set S → Set S → ℕ) (s : Set S),
          (drawingSets S).choose X Y ∧ (Y ⊆ Z.2 ∧ E X Y ⊆ E Z.1 Z.2) ∧
          (isCellular S).choose X ∧ (tangleDistances S).choose X Y (n-2) W e ∧
          s ∈ reg X ∧ r ⊆ s ∧ U ⊆ X ∪ s ∧
          (∀ a ∈ A U V ∩ A X Y, ∀ b ∈ A U V ∩ A X Y, d a b - 4 ≤ e a b) ∧
          (∀ a ∈ A U V ∩ A X Y, d a r - 2 ≤ e a s) ∧
          (∀ a ∈ A U V, a ⊆ s → d a r ≤ 3) := by
  exact ⟨_,Iff.rfl⟩
theorem inducedSides (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set (R × R) → Set (R × R) → ℕ → Prop, ∀ U V T W n, q U V T W n ↔
      let trim := fun (A : R) => (A.val.1 ∩ V,A.val.2.1 ∩ E U V,
        fun e v => A.val.2.2 e v ∧ e ∈ E U V ∧ v ∈ V ∧ v ∈ closure e)
      ∀ A B : R, (A,B) ∈ T → (A.val.1 ∩ B.val.1).ncard < n →
        ∃ X Y : R, X.val = trim A ∧ Y.val = trim B ∧ (X,Y) ∈ W := by
  intro R E
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem clearedDistance :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let E := (cellsOn S).exists.choose
      (sealedSurface S).choose → ConnectedSpace S → ∀ (U V X Y : Set S) (n k : ℕ)
        (T : Set (R × R)) (d : Set S → Set S → ℕ) (z : Set S),
        let A := (edgeAtoms S).choose U V
        let B := (edgeAtoms S).choose X Y
        let l := n - 4*k - 2
        (drawingSets S).choose U V → (drawingSets S).choose X Y → 4*k+3 ≤ n →
        (tangleDistances S).choose U V n T d → z ∈ A → (Y ⊆ V ∧ E X Y ⊆ E U V) →
        (isCellular S).choose X →
        (∀ e ∈ E U V \ E X Y, d z e ≤ k) → (z ∈ E U V \ E X Y → 2 ≤ k) →
        ∃ (W : Set (R × R)) (f : Set S → Set S → ℕ),
          ((tangleDistances S).choose X Y l W f ∧ (inducedSides S).choose X Y T W l ∧
            (∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ B, ∀ y ∈ B, a ⊆ x → b ⊆ y →
              d a b - 4*k - 2 ≤ f x y ∧ f x y ≤ d a b)) ∧
          ∀ (W' : Set (R × R)) (g : Set S → Set S → ℕ), (tangleDistances S).choose X Y l W' g →
            (∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ B, ∀ y ∈ B, a ⊆ x → b ⊆ y → d a b - 4*k - 2 ≤ g x y) →
            W' = W := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → slopeFacts.choose →
  afterDeletion.choose → singleContact.choose → starBound.choose ∧ oneVertex.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose →
  singleContact.choose → dualTransfer.choose → dualSmall.choose → starBound.choose → oneVertex.choose →
  dropRegion.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → slopeFacts.choose →
  dropRegion.choose → clearedDistance.choose

def H4 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → widePaths.choose → transactionBound.choose → uncrossed.choose → acrossRing.choose →
  manyRings.choose → slopeFacts.choose → metricRestriction.choose → excision.choose →
  distantStrip.choose → handleBound.choose → crosscapBound.choose → separatedPath.choose → independentEyes.choose →
  clearedDistance.choose → addHorn.choose ∧ addHair.choose ∧ spanOrSplit.choose

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro a b c g e f m d x w t u i l z j k p q r s h y v a' b'
  obtain ⟨α,β⟩ := a e f m z y v
  exact g e f m d x w t u i l z j k p q r s h (c e f m z (b e f m v a' b' α β))

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1

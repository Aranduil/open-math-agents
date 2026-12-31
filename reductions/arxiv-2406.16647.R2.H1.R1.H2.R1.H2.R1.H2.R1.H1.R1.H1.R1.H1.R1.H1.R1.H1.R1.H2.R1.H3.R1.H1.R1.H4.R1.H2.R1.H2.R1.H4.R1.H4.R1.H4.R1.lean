import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1
theorem zoneAround (S : Type) [TopologicalSpace S] :
    let P := EuclideanSpace ℝ (Fin 2)
    ∃ q : Set S → Set S → (Set S → Set S → ℕ) → ℕ → Set S → Set S → Prop, ∀ U V d l z D,
      q U V d l z D ↔
        let B := closure D ∩ closure (univ \ D)
        z ∈ (edgeAtoms S).choose U V ∧ (IsOpen D ∧ Nonempty (↥(Metric.ball (0 : P) 1) ≃ₜ D)) ∧
        z ⊆ D ∧ Nonempty (Circle ≃ₜ B) ∧ Nonempty (↥(Metric.closedBall (0 : P) 1) ≃ₜ closure D) ∧
        B ⊆ U ∧ (∀ a ∈ (edgeAtoms S).choose U V, a ⊆ closure D → d z a ≤ l) ∧
        ((z ∈ (cellsOn S).exists.choose U V) → 2 ≤ l) := by
  intro P
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem remoteSide :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (U V : Set S) (n : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ) (A B : R) (z : Set S),
        (drawingSets S).choose U V → (sealedSurface S).choose → ConnectedSpace S →
        ((cellsOn S).exists.choose U V).Nonempty → (tangleDistances S).choose U V n T d →
        z ∈ (edgeAtoms S).choose U V → (A,B) ∈ T → B.val.2.1 ≠ {z} →
        ∃ e ∈ B.val.2.1, n - (A.val.1 ∩ B.val.1).ncard ≤ d z e := by
  exact ⟨_,Iff.rfl⟩

theorem circuitsInside :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let E := (cellsOn S).exists.choose
      ∀ (U V M N X Y : Set S) (n l : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ)
        (f : Set S → Set S → Set S) (z D : Set S),
        (drawingSets S).choose U V → (drawingSets S).choose M N → (drawingSets S).choose X Y →
        (sealedSurface S).choose → ConnectedSpace S →
        (tangleDistances S).choose U V n T d → (radialOn S).choose U V M N →
        (slopesOn S).choose U V M N n T f → (zoneAround S).choose U V d l z D →
        (drawnCycles S).choose X Y → (Y ⊆ N ∧ E X Y ⊆ E M N) →
        X ⊆ closure D → (E X Y).ncard < 2 * (n-l) → f X Y ⊆ closure D := by
  exact ⟨_,Iff.rfl⟩
theorem broadZone :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (U V : Set S) (n k : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ) (z : Set S),
        (drawingSets S).choose U V → (sealedSurface S).choose → ConnectedSpace S →
        (tangleDistances S).choose U V n T d → z ∈ (edgeAtoms S).choose U V → 2 ≤ k → k+3 ≤ n →
        ∃ D, (zoneAround S).choose U V d (k+2) z D ∧ ∀ a ∈ (edgeAtoms S).choose U V, d z a < k → a ⊆ D := by
  exact ⟨_,Iff.rfl⟩

theorem rigidZone :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (U V : Set S) (n k : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ) (z : Set S),
        (drawingSets S).choose U V → (sealedSurface S).choose → ConnectedSpace S → (rigidRegions S).choose U V →
        (tangleDistances S).choose U V n T d → z ∈ (edgeAtoms S).choose U V → 2 ≤ k → k+6 ≤ n →
        ∃ D, (zoneAround S).choose U V d (k+5) z D ∧
          (let Z := (subChart S).choose U V (univ \ D)
           (rigidRegions S).choose Z.1 Z.2) ∧ ∀ a ∈ (edgeAtoms S).choose U V, d z a < k → a ⊆ D := by
  exact ⟨_,Iff.rfl⟩

theorem leavesZone (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let A := (edgeAtoms S).choose
    ∃ q : Set S → Set S → Set (R × R) → (Set S → Set S → ℕ) → ℕ → ℕ → Set S →
          Set (R × R) → (Set S → Set S → ℕ) → Prop, ∀ U V T d n l D W e,
      q U V T d n l D W e ↔
        let Z := (subChart S).choose U V (univ \ D)
        let m := n-4*l-2
        (tangleDistances S).choose Z.1 Z.2 m W e ∧ (inducedSides S).choose Z.1 Z.2 T W m ∧
        ∀ a ∈ A U V, ∀ b ∈ A U V, ∀ x ∈ A Z.1 Z.2, ∀ y ∈ A Z.1 Z.2,
          a ⊆ x → b ⊆ y → d a b - 4*l - 2 ≤ e x y ∧ e x y ≤ d a b := by
  intro R A
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem fieldPaths (S : Type) [TopologicalSpace S] :
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set S → Set S → Set S → ℕ → Prop, ∀ U V M X B k,
      q U V M X B k ↔ ∃ P Q : Fin k → Set S, (∀ i, (drawingSets S).choose (P i) (Q i)) ∧
        (∀ i, ∃ x ∈ M, ∃ y ∈ X, (carryPaths S).choose (P i) (Q i) x y ∧
          (Q i ⊆ V ∧ E (P i) (Q i) ⊆ E U V) ∧ P i ∩ (U ∩ B) = {y}) ∧
        Pairwise (fun i j => Disjoint (Q i) (Q j)) := by
  intro E
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem regionSteps (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → Set S → ℕ, ∀ U X Y, q U X Y =
      sInf {k : ℕ | ∃ (v : Fin (k+1) → S) (r : Fin k → Set S), v 0 ∈ X ∧ v (Fin.last k) ∈ Y ∧
        ∀ i, r i ∈ (connectedComponentIn (univ \ U)) '' (univ \ U) ∧
          v i.castSucc ∈ closure (r i) ∧ v i.succ ∈ closure (r i)} := by
  exact ⟨_,fun _ _ _ => rfl⟩

theorem battlefield (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let E := (cellsOn S).exists.choose
    let A := (edgeAtoms S).choose
    let bd := fun D : Set S => closure D ∩ closure (univ \ D)
    ∃ q : Set S → Set S → Set (R × R) → (Set S → Set S → ℕ) → ℕ → ℕ →
      Set S → Set S → Set S → Set S → Set S → Prop,
      ∀ U V T d n k z D L M X, q U V T d n k z D L M X ↔
        let Z := (subChart S).choose U V (univ \ D)
        (4 ≤ k ∧ Even k ∧ 12*k+15 ≤ n ∧ z ∈ A U V) ∧
        (zoneAround S).choose U V d (3*k+3) z D ∧ (rigidRegions S).choose Z.1 Z.2 ∧
        (X ⊆ V ∩ bd D ∧ ∃ W e, (leavesZone S).choose U V T d n (3*k+3) D W e ∧
          (freeVertices S (Set S)).choose Z.2 W (n-4*(3*k+3)-2) X) ∧
        ((drawnCycles S).choose L M ∧ (M ⊆ V ∧ E L M ⊆ E U V) ∧ L ⊆ D ∧
          (fieldPaths S).choose U V M X (bd D) k) ∧
        1 + k/2 ≤ (regionSteps S).choose U L (bd D) ∧
        ∃ Y : Set S, (IsOpen Y ∧ Nonempty (↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ Y)) ∧
          Y ⊆ D ∧ bd Y = L ∧ ∀ a ∈ A U V, d z a < k → a ⊆ Y := by
  intro R E A bd
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem fieldExistence :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (U V : Set S) (n k : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ) (z : Set S),
        (drawingSets S).choose U V → (sealedSurface S).choose → ConnectedSpace S → (rigidRegions S).choose U V →
        (tangleDistances S).choose U V n T d → z ∈ (edgeAtoms S).choose U V → 4 ≤ k → Even k → 16*k+17 ≤ n →
        ∃ D L M X, (drawingSets S).choose L M ∧ (battlefield S).choose U V T d n k z D L M X := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → slopeFacts.choose →
  remoteSide.choose ∧ circuitsInside.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → slopeFacts.choose →
  clearedDistance.choose → remoteSide.choose → circuitsInside.choose →
  broadZone.choose ∧ rigidZone.choose ∧ fieldExistence.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → widePaths.choose →
  clearedDistance.choose → broadZone.choose → rigidZone.choose → addHorn.choose

def H4 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → widePaths.choose → transactionBound.choose → uncrossed.choose → acrossRing.choose →
  manyRings.choose → slopeFacts.choose → metricRestriction.choose → excision.choose →
  distantStrip.choose → handleBound.choose → crosscapBound.choose → separatedPath.choose → independentEyes.choose →
  clearedDistance.choose → remoteSide.choose → circuitsInside.choose →
  broadZone.choose → rigidZone.choose → fieldExistence.choose → addHair.choose ∧ spanOrSplit.choose

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro a b c g e f m d x w t u i l z j k p q r s h y
  obtain ⟨α,β⟩ := a e f z
  obtain ⟨γ,δ,ε⟩ := b e f m z y α β
  exact ⟨c e f m w y γ δ,g e f m d x w t u i l z j k p q r s h y α β γ δ ε⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1

import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
theorem isCellular (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Prop, ∀ U, q U ↔ ConnectedSpace S ∧
      ∀ r ∈ (connectedComponentIn (univ \ U)) '' (univ \ U),
        IsOpen r ∧ Nonempty (↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ r) := by
  exact ⟨_,fun _ => Iff.rfl⟩

theorem inheritsOn (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set S → Set S → ℕ → Set (R × R) → Set (R × R) → Prop,
      ∀ U V U' V' n T T', q U V U' V' n T T' ↔
        let trim := fun (A : R) => (A.val.1 ∩ V',A.val.2.1 ∩ E U' V',
          fun e v => A.val.2.2 e v ∧ e ∈ E U' V' ∧ v ∈ V' ∧ v ∈ closure e)
        ∃ H : R, H.val = (V,E U V,fun e v => e ∈ E U V ∧ v ∈ V ∧ v ∈ closure e) ∧
          ∀ A B : R, (A,B) ∈ T ↔
            (separationsOn S (Set S)).exists.choose H A B ∧ (A.val.1 ∩ B.val.1).ncard < n ∧
            ∃ C D : R, C.val = trim A ∧ D.val = trim B ∧ (C,D) ∈ T' := by
  intro R E
  exact ⟨_,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem metricRestriction :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let E := (cellsOn S).exists.choose
      ∀ (U V U' V' : Set S) (θ θ' : ℕ) (T T' : Set (R × R)) (d d' : Set S → Set S → ℕ),
        let A := (edgeAtoms S).choose U V
        let A' := (edgeAtoms S).choose U' V'
        (drawingSets S).choose U V → (drawingSets S).choose U' V' →
        (sealedSurface S).choose → ConnectedSpace S →
        (tangleDistances S).choose U V θ T d → (V' ⊆ V ∧ E U' V' ⊆ E U V) →
        (isCellular S).choose U' → θ' ≤ θ → (tangleDistances S).choose U' V' θ' T' d' →
        (∀ k : ℕ,
          (∀ a ∈ A, ∀ b ∈ A, ∀ a' ∈ A', ∀ b' ∈ A',
            a ⊆ a' → b ⊆ b' → d a b - k ≤ d' a' b') →
          ∀ a ∈ A, ∀ b ∈ A, ∀ a' ∈ A', ∀ b' ∈ A',
            a ⊆ a' → b ⊆ b' → min (d' a' b') (θ - k) ≤ d a b) ∧
        (θ = θ' → (inheritsOn S).choose U V U' V' θ' T T' →
          ∀ a ∈ A, ∀ b ∈ A, ∀ a' ∈ A', ∀ b' ∈ A',
            a ⊆ a' → b ⊆ b' → d' a' b' ≤ d a b) := by
  exact ⟨_,Iff.rfl⟩

theorem excision :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (U V : Set S) (θ lam : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ) (z : Set S),
        let A := (edgeAtoms S).choose U V
        let E := (cellsOn S).exists.choose U V
        (drawingSets S).choose U V → (sealedSurface S).choose → ConnectedSpace S →
        (tangleDistances S).choose U V θ T d → E.Nonempty → z ∈ A → lam < θ → (z ∈ E → 2 ≤ lam) →
        let F := {e ∈ E | lam < d z e} ∩ E
        let Y := ((∅ : Set S) ∩ V) ∪ ⋃ e ∈ F, closure e ∩ V
        (isCellular S).choose (Y ∪ ⋃ e ∈ F, closure e) := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → slopeFacts.choose →
  metricRestriction.choose ∧ excision.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → widePaths.choose → transactionBound.choose → uncrossed.choose → acrossRing.choose →
  manyRings.choose → slopeFacts.choose → metricRestriction.choose → excision.choose →
  addHorn.choose ∧ addHair.choose ∧ spanOrSplit.choose

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 :=
  fun a b e f m d x w t u c l z => b e f m d x w t u c l z (a e f z).1 (a e f z).2

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1

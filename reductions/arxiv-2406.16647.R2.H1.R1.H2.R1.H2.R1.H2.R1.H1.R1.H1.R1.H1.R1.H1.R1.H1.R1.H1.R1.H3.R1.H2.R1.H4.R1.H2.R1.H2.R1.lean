import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
theorem markedFrame (S : Type) [TopologicalSpace S] :
    let B := {x : S | ¬ ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))}
    let d := fun s : Set S => closure s \ s
    let ends := fun L : Set S => {x | ∃ y : S, ∃ f : unitInterval ≃ₜ L, (f 0).1 = x ∧ (f 1).1 = y}
    ∃ q : Set S → (Set S → List S) → (Set S → Prop) → Prop, ∀ V γ long,
      q V γ long ↔
        let E := (cellsOn S).exists.choose B V
        V ⊆ B ∧ V.Finite ∧ E.Finite ∧
        (∀ s ∈ E, (d s).ncard = 2 ∧ (d s).Finite ∧ Nonempty (unitInterval ≃ₜ closure s) ∧
          ends (closure s) = d s) ∧
        (∀ s ∈ E, (γ s).Nodup) ∧ (∀ s ∈ E, {v | v ∈ γ s} = d s) ∧
        ∀ s ∈ E, ∀ t ∈ E, s ≠ t → long s → long t → Disjoint (d s) (d t) := by
  intro B d ends
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem coherentSign (S : Type) [TopologicalSpace S] :
    let P := EuclideanSpace ℝ (Fin 2)
    let F := fun (T : Type) [TopologicalSpace T] =>
      {x : T | ¬ ∃ A : Set T, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
    let B := fun A : Set S => Subtype.val '' F A
    let D := fun A : Set S => Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ A)
    ∃ q : (Set S → S → S → S → Prop) → Prop, ∀ p, q p ↔
      (∀ A : Set S, D A → ∃ φ : Circle → S, Continuous φ ∧ Injective φ ∧ range φ = B A ∧
        ∀ a b c : Circle, a ≠ b → b ≠ c → a ≠ c → (p A (φ a) (φ b) (φ c) ↔
          ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 2 * Real.pi ∧ b = a * Circle.exp s ∧ c = a * Circle.exp t)) ∧
      ∀ A C : Set S, D A → D C → A ⊆ C → ∀ a b c : S,
        a ∈ B A ∩ B C → b ∈ B A ∩ B C → c ∈ B A ∩ B C →
        a ≠ b → b ≠ c → a ≠ c → (p A a b c ↔ p C a b c) := by
  intro P F B D
  exact ⟨_,fun _ => Iff.rfl⟩

theorem featureCover :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let P := EuclideanSpace ℝ (Fin 2)
      let F := fun (T : Type) [TopologicalSpace T] =>
        {x : T | ¬ ∃ A : Set T, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
      let B := fun A : Set S => Subtype.val '' F A
      let D := fun A : Set S => Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ A)
      let E := (cellsOn S).exists.choose
      (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ X : Set S, ∃ Y : Set (EuclideanHalfSpace 2),
        IsOpen X ∧ IsOpen Y ∧ x ∈ X ∧ Nonempty (X ≃ₜ Y)) → ConnectedSpace S →
      ∀ V γ long, (markedFrame S).choose V γ long → ∀ n : ℕ,
      ∃ A : Set (Set S × Set S), A.Finite ∧ ∀ U W : Set S, (drawingSets S).choose U W →
        (∀ e ∈ E U W, Disjoint e (F S)) →
        (∀ v ∈ W, ∃ e ∈ E U W, v ∈ closure e \ e) →
        (∀ s ∈ E (F S) V, ¬ long s → Disjoint U s) →
        W.ncard + (E U W).ncard ≤ n →
        ∃ H ∈ A, (drawingSets S).choose H.1 H.2 ∧ ∃ f : S ≃ₜ S,
          (∀ v ∈ V, f v = v) ∧ (∀ s ∈ E (F S) V, f '' s = s) ∧
          (∀ p, (coherentSign S).choose p → ∀ Δ : Set S, D Δ → ∀ a b c : S,
            a ∈ B Δ → b ∈ B Δ → c ∈ B Δ → a ≠ b → b ≠ c → a ≠ c →
            (p (f '' Δ) (f a) (f b) (f c) ↔ p Δ a b c)) ∧
          f '' H.1 = U ∧ f '' H.2 = W := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → arcSystems.choose → featureCover.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  directedBound.choose → metricFacts.choose → connectDiscs.choose → featureCover.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 :=
  fun a b e f p x g m c => b e f p x g m c (a e f x)
end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1

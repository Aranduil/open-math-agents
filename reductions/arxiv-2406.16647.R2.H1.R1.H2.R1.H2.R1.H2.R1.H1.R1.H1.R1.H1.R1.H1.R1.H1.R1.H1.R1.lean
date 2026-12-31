import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

theorem chordLinks :
    let P := EuclideanSpace ℝ (Fin 2)
    let C := Metric.closedBall (0 : P) 1
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S],
      let bd := {x : S | ¬ ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ↥(Metric.ball (0 : P) 1))}
      let cross := fun (a c b d : S) =>
        a ∈ bd ∧ b ∈ bd ∧ c ∈ bd ∧ d ∈ bd ∧
        a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
        connectedComponentIn (bd \ {a,c}) b ≠ connectedComponentIn (bd \ {a,c}) d
      let line := fun (A : Set S) (u v : S) => ∃ f : unitInterval ≃ₜ A, (f 0).1 = u ∧ (f 1).1 = v
      ∀ (U V : Set S), (drawingSets S).choose U V → Nonempty (C ≃ₜ S) → bd ∩ U ⊆ V →
      ∀ (p : ℕ) (Z : Fin p → Set S), (∀ j, (Z j).Nonempty) → (⋃ j, Z j) = V ∩ bd →
      (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) →
      (¬ ∃ D ∈ range Z, ∃ F ∈ range Z, D ≠ F ∧ ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ F, ∃ d ∈ F, cross a b c d) →
      (∀ (x y : S) (A B L : Set S), line A x y → line B x y → line L x y →
        A ∩ B = {x,y} → A ∩ L = {x,y} → B ∩ L = {x,y} → bd = A ∪ B → L ∩ bd = {x,y} →
        L ∩ U ⊆ V → min (V ∩ A).ncard (V ∩ B).ncard ≤ (V ∩ L).ncard) →
      (connectingSets S p).choose U V (V ∩ bd) Z := by
  intro P C
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → metricFacts.choose

def H2 : Prop := chordLinks.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose →
  metricFacts.choose → chordLinks.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose ∧ connectDiscs.choose

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := fun a b c e f => ⟨(c e f (a e) b).1,a e,(c e f (a e) b).2⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

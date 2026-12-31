import OMAReductions.R_TuzaConjecture_tuza_conjecture_R3_H2_R1

-- Reduction TuzaConjecture.tuza_conjecture.R3.H2.R1.H2.R1 of step TuzaConjecture.tuza_conjecture.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_TuzaConjecture_tuza_conjecture_R3_H2_R1_H2_R1

open TuzaConjecture Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Nonempty V → 10 < Fintype.card V → (∀ F : SimpleGraph V, F < G → triangleCoverNumber F ≤ 2 * trianglePackingNumber F) →
    (∀ (P S : Finset (Finset V)) (B X : Finset V → Finset V),
      IsTrianglePacking G (P : Set (Finset V)) → P.card = trianglePackingNumber G →
      S ⊆ P → (∀ t ∈ S, B t ⊆ t ∧ (B t).card = 2 ∧ 3 ≤ (X t).card ∧
        ∀ x ∈ X t, x ∉ t ∧ G.IsNClique 3 (insert x (B t)) ∧
          ∀ a ∈ B t, ∀ s ∈ P, a ∈ s → x ∉ s) →
      2 * S.card < P.card) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), ¬ Nonempty V → 10 < Fintype.card V → (∀ F : SimpleGraph V, F < G → triangleCoverNumber F ≤ 2 * trianglePackingNumber F) →
    (∀ (P S : Finset (Finset V)) (B X : Finset V → Finset V),
      IsTrianglePacking G (P : Set (Finset V)) → P.card = trianglePackingNumber G →
      S ⊆ P → (∀ t ∈ S, B t ⊆ t ∧ (B t).card = 2 ∧ 3 ≤ (X t).card ∧
        ∀ x ∈ X t, x ∉ t ∧ G.IsNClique 3 (insert x (B t)) ∧
          ∀ a ∈ B t, ∀ s ∈ P, a ∈ s → x ∉ s) →
      2 * S.card < P.card) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 →
    OMA.R_TuzaConjecture_tuza_conjecture_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G hc
  · exact @h2 V _inst1 _inst2 G hc

end OMA.R_TuzaConjecture_tuza_conjecture_R3_H2_R1_H2_R1

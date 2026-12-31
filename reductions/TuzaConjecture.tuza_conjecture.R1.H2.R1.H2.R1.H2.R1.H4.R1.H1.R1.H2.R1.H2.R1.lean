import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

-- Reduction TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1 of step TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph TuzaConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → 10 < Fintype.card V → 5 ≤ trianglePackingNumber G →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (¬ ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m ⊕ Fin m ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    ∀ (m n : ℕ), 0 < m → m < n → ∀ (f : Fin m ⊕ Fin n ≃ V),
    (∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    ({p : Fin m × Fin m | p.1 < p.2 ∧ G.Adj (f (.inl p.1)) (f (.inl p.2))} : Set _).ncard <
      ({p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (f (.inr p.1)) (f (.inr p.2))} : Set _).ncard →
    (¬ ∃ c : Fin n → Fin n → Fin m, (∀ i j, c i j = c j i) ∧
      ∀ i j k, G.Adj (f (.inr i)) (f (.inr j)) → G.Adj (f (.inr i)) (f (.inr k)) →
        c i j = c i k → j = k) →
    2 * m < n → triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → 10 < Fintype.card V → 5 ≤ trianglePackingNumber G →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (¬ ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m ⊕ Fin m ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    ∀ (m n : ℕ), 0 < m → m < n → ∀ (f : Fin m ⊕ Fin n ≃ V),
    (∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    ({p : Fin m × Fin m | p.1 < p.2 ∧ G.Adj (f (.inl p.1)) (f (.inl p.2))} : Set _).ncard <
      ({p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (f (.inr p.1)) (f (.inr p.2))} : Set _).ncard →
    (¬ ∃ c : Fin n → Fin n → Fin m, (∀ i j, c i j = c j i) ∧
      ∀ i j k, G.Adj (f (.inr i)) (f (.inr j)) → G.Adj (f (.inr i)) (f (.inr k)) →
        c i j = c i k → j = k) →
    2 * m < n → triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 →
    OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

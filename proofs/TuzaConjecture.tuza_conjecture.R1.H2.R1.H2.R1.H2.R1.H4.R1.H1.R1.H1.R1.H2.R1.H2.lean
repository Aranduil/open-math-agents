import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1

-- Step TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1.R1.H2.R1
-- Credit: @doncan-orozco
-- H2 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → 10 < Fintype.card V → 5 ≤ trianglePackingNumber G →     (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →       trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →     (¬ ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m ⊕ Fin m ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →     ∀ (m n : ℕ), 0 < m → m < n → ∀ (f : Fin m ⊕ Fin n ≃ V),     (∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →     ({p : Fin m × Fin m | p.1 < p.2 ∧ G.Adj (f (.inl p.1)) (f (.inl p.2))} : Set _).ncard <       ({p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (f (.inr p.1)) (f (.inr p.2))} : Set _).ncard →     (¬ ∃ c : Fin n → Fin n → Fin m, (∀ i j, c i j = c j i) ∧       ∀ i j k, G.Adj (f (.inr i)) (f (.inr j)) → G.Adj (f (.inr i)) (f (.inr k)) →         c i j = c i k → j = k) →     n ≤ 2 * m → triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro V _ G hV hcard
  haveI := not_nonempty_iff.mp hV
  rw [Fintype.card_eq_zero] at hcard
  exact absurd hcard (by decide)


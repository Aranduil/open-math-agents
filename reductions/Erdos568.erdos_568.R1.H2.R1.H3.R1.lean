import OMAReductions.R_Erdos568_erdos_568_R1_H2_R1

-- Reduction Erdos568.erdos_568.R1.H2.R1.H3.R1 of step Erdos568.erdos_568.R1.H2.R1.H3
-- Credit: @adavidzh

open scoped Classical

namespace OMA.R_Erdos568_erdos_568_R1_H2_R1_H3_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), k % 2 = 0 → (∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin k → Fin (C₁ * n), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧ ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v))) →
    (∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin k → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v)) →
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (n N : ℕ) (H : SimpleGraph (Fin n)) (U : Finset (Fin n)),
      (∀ x ∈ U, 3 ≤ (U.filter (H.Adj x)).card) →
      ∀ (C : SimpleGraph (Fin N)) (P : Finset (Fin N)),
      (¬ ∃ f : Fin k → Fin N, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) →
      (∀ A : Finset (Fin N), A ⊆ P → A.card ≤ 2 →
        B * ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤
          (P.filter fun x => ∀ y ∈ A, ¬ C.Adj x y).card) →
      ∃ g : U → Fin N, Function.Injective g ∧ (∀ x, g x ∈ P) ∧
        ∀ x y : U, H.Adj x y → ¬ C.Adj (g x) (g y)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), k % 2 ≠ 0 → (∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin k → Fin (C₁ * n), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧ ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v))) →
    (∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin k → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v)) →
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (n N : ℕ) (H : SimpleGraph (Fin n)) (U : Finset (Fin n)),
      (∀ x ∈ U, 3 ≤ (U.filter (H.Adj x)).card) →
      ∀ (C : SimpleGraph (Fin N)) (P : Finset (Fin N)),
      (¬ ∃ f : Fin k → Fin N, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) →
      (∀ A : Finset (Fin N), A ⊆ P → A.card ≤ 2 →
        B * ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤
          (P.filter fun x => ∀ y ∈ A, ¬ C.Adj x y).card) →
      ∃ g : U → Fin N, Function.Injective g ∧ (∀ x, g x ∈ P) ∧
        ∀ x y : U, H.Adj x y → ¬ C.Adj (g x) (g y)

theorem main : H1 → H2 →
    OMA.R_Erdos568_erdos_568_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k G
  by_cases hc : k % 2 = 0
  · exact @h1 k G hc
  · exact @h2 k G hc

end OMA.R_Erdos568_erdos_568_R1_H2_R1_H3_R1

import OMAReductions.R_mo_513849_R1

-- Reduction mo-513849.R1.H2.R1 of step mo-513849.R1.H2
-- Credit: @adavidzh


namespace OMA.R_mo_513849_R1_H2_R1

open Finset Filter OMA.S_mo_513849
open scoped Topology
open OMA.R_mo_513849_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → ∃ (b : ℕ) (η : ℝ), 0 < η ∧ ∃ K : ℕ,
  ∀ (k n : ℕ) (c : Fin n → Fin n → Fin k), K ≤ k →
    δ ≤ (n : ℝ) / 3 ^ k →
    (∀ x y, c x y = c y x) →
    (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
    (∀ i, ∃ f : Fin n → Fin 3, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    (∀ (I : Finset (Fin k)) (S : Finset (Fin n)), I.card ≤ b →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) →
      (S.card : ℝ) / 3 ^ (k-I.card) ≤ (1+η) * ((n : ℝ) / 3 ^ k)) →
    (∀ i, ¬ ∃ f : Fin n → Fin 2, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    ¬ (∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i) → False

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → ∃ (b : ℕ) (η : ℝ), 0 < η ∧ ∃ K : ℕ,
  ∀ (k n : ℕ) (c : Fin n → Fin n → Fin k), K ≤ k →
    δ ≤ (n : ℝ) / 3 ^ k →
    (∀ x y, c x y = c y x) →
    (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
    (∀ i, ∃ f : Fin n → Fin 3, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    (∀ (I : Finset (Fin k)) (S : Finset (Fin n)), I.card ≤ b →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) →
      (S.card : ℝ) / 3 ^ (k-I.card) ≤ (1+η) * ((n : ℝ) / 3 ^ k)) →
    (∀ i, ¬ ∃ f : Fin n → Fin 2, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    ¬ (∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i) → False

theorem main : H1 → H2 →
    OMA.R_mo_513849_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_mo_513849_R1_H2_R1

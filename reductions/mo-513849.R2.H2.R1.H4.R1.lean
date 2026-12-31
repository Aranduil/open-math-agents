import OMAReductions.R_mo_513849_R2_H2_R1

-- Reduction mo-513849.R2.H2.R1.H4.R1 of step mo-513849.R2.H2.R1.H4
-- Credit: @adavidzh


namespace OMA.R_mo_513849_R2_H2_R1_H4_R1

open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ,
    ∀ k n : ℕ, K ≤ k → ε ≤ (n : ℝ) / 3^k →
    ∀ c : Fin n → Fin n → Fin k, (
        (∀ a b, c a b = c b a) ∧
        (∀ i a b d, a ≠ b → b ≠ d → a ≠ d →
          ¬ (c a b = i ∧ c b d = i ∧ c a d = i)) ∧
        (∀ i, ∃ f : Fin n → Fin 3, ∀ a b, a ≠ b → c a b = i → f a ≠ f b)) →
      (∀ I : Finset (Fin k), 2 * I.card ≤ k →
        ∀ f : Fin n → Fin (3^I.card), (∀ x y, x ≠ y → f x = f y → c x y ∉ I) →
        ∀ σ : Equiv.Perm (Fin (3^I.card)), (∀ j, σ j ≠ j) →
          ∃ S : Finset (Fin n), (n : ℝ) ≤ S.card + η * n ∧
            ∃ g : ↥S ↪ Fin n, ∀ x : ↥S, f (g x) = σ (f x) ∧ c x (g x) ∈ I) → False

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ,
    ∀ k n : ℕ, K ≤ k → ε ≤ (n : ℝ) / 3^k →
    ∀ c : Fin n → Fin n → Fin k, (
        (∀ a b, c a b = c b a) ∧
        (∀ i a b d, a ≠ b → b ≠ d → a ≠ d →
          ¬ (c a b = i ∧ c b d = i ∧ c a d = i)) ∧
        (∀ i, ∃ f : Fin n → Fin 3, ∀ a b, a ≠ b → c a b = i → f a ≠ f b)) →
      (∀ I : Finset (Fin k), 2 * I.card ≤ k →
        ∀ f : Fin n → Fin (3^I.card), (∀ x y, x ≠ y → f x = f y → c x y ∉ I) →
        ∀ σ : Equiv.Perm (Fin (3^I.card)), (∀ j, σ j ≠ j) →
          ∃ S : Finset (Fin n), (n : ℝ) ≤ S.card + η * n ∧
            ∃ g : ↥S ↪ Fin n, ∀ x : ↥S, f (g x) = σ (f x) ∧ c x (g x) ∈ I) → False

theorem main : H1 → H2 →
    OMA.R_mo_513849_R2_H2_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_mo_513849_R2_H2_R1_H4_R1

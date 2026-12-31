import OMAStatements.S_mo_454931

-- Reduction mo-454931.R1 of Are the lower elementary functions closed under limited recursion?
-- Credit: @adavidzh

namespace OMA.R_mo_454931_R1
open OMA.S_mo_454931

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (g : (Fin n → ℕ) → ℕ) (h : (Fin (n + 2) → ℕ) → ℕ) (j f : (Fin (n + 1) → ℕ) → ℕ), n % 2 = 0 → LowerElem n g → LowerElem (n + 2) h → LowerElem (n + 1) j →
      (∀ u : Fin n → ℕ, f (Fin.snoc u 0) = g u) →
      (∀ (u : Fin n → ℕ) (i : ℕ),
        f (Fin.snoc u (i + 1)) = h (Fin.snoc (Fin.snoc u i) (f (Fin.snoc u i)))) →
      (∀ (u : Fin n → ℕ) (i : ℕ), f (Fin.snoc u i) ≤ j (Fin.snoc u i)) →
      LowerElem (n + 1) f

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (g : (Fin n → ℕ) → ℕ) (h : (Fin (n + 2) → ℕ) → ℕ) (j f : (Fin (n + 1) → ℕ) → ℕ), n % 2 ≠ 0 → LowerElem n g → LowerElem (n + 2) h → LowerElem (n + 1) j →
      (∀ u : Fin n → ℕ, f (Fin.snoc u 0) = g u) →
      (∀ (u : Fin n → ℕ) (i : ℕ),
        f (Fin.snoc u (i + 1)) = h (Fin.snoc (Fin.snoc u i) (f (Fin.snoc u i)))) →
      (∀ (u : Fin n → ℕ) (i : ℕ), f (Fin.snoc u i) ≤ j (Fin.snoc u i)) →
      LowerElem (n + 1) f

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_454931.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n g h j f
  by_cases hc : n % 2 = 0
  · exact @h1 n g h j f hc
  · exact @h2 n g h j f hc

end OMA.R_mo_454931_R1

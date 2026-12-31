import OMAReductions.R_mo_513849_R3

-- Reduction mo-513849.R3.H2.R1 of step mo-513849.R3.H2
-- Credit: @adavidzh


namespace OMA.R_mo_513849_R3_H2_R1

open Finset Filter OMA.S_mo_513849
open scoped Topology
open OMA.R_mo_513849_R3

/-- First half. -/
def H1 : Prop :=
  ∃ (j : ℕ), j % 2 = 0 ∧ 4 ≤ j ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ,
    ∀ k n : ℕ, K ≤ k → δ ≤ (n : ℝ) / (j : ℝ)^k →
    ∀ c : Fin n → Fin n → Fin k,
    (∀ x y, c x y = c y x) →
    (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
    (∀ i, ∃ f : Fin n → Fin j, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    ∃ (t : ℕ) (p : ℕ → ℕ) (I : ℕ → Finset (Fin k))
      (f : ∀ a : ℕ, Fin n → Fin (j ^ (I a).card))
      (σ : ∀ a : ℕ, Equiv.Perm (Fin (j ^ (I a).card))),
      (∑ a ∈ range t, (I a).card) ≤ k ∧
      (∀ a < t, p a ≤ a ∧ 2 * (I a).card ≤ k ∧
        (∀ x y, x ≠ y → f a x = f a y → c x y ∉ I a) ∧ ∀ z, σ a z ≠ z) ∧
      ∀ g : ℕ → Equiv.Perm (Fin n), g 0 = 1 → ∀ S : Finset (Fin n),
        (∀ x ∈ S, ∀ a < t, f a (g (a+1) x) = σ a (f a (g (p a) x)) ∧
          c (g (p a) x) (g (a+1) x) ∈ I a) →
        (S.card : ℝ) + η * n < n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-513849.R2.H2.R1.H3.lean
-- Defect Hall argument by @pankajarm.

/-- Second half. -/
def H2 : Prop :=
  ∃ (j : ℕ), j % 2 ≠ 0 ∧ 4 ≤ j ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ,
    ∀ k n : ℕ, K ≤ k → δ ≤ (n : ℝ) / (j : ℝ)^k →
    ∀ c : Fin n → Fin n → Fin k,
    (∀ x y, c x y = c y x) →
    (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
    (∀ i, ∃ f : Fin n → Fin j, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    ∃ (t : ℕ) (p : ℕ → ℕ) (I : ℕ → Finset (Fin k))
      (f : ∀ a : ℕ, Fin n → Fin (j ^ (I a).card))
      (σ : ∀ a : ℕ, Equiv.Perm (Fin (j ^ (I a).card))),
      (∑ a ∈ range t, (I a).card) ≤ k ∧
      (∀ a < t, p a ≤ a ∧ 2 * (I a).card ≤ k ∧
        (∀ x y, x ≠ y → f a x = f a y → c x y ∉ I a) ∧ ∀ z, σ a z ≠ z) ∧
      ∀ g : ℕ → Equiv.Perm (Fin n), g 0 = 1 → ∀ S : Finset (Fin n),
        (∀ x ∈ S, ∀ a < t, f a (g (a+1) x) = σ a (f a (g (p a) x)) ∧
          c (g (p a) x) (g (a+1) x) ∈ I a) →
        (S.card : ℝ) + η * n < n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-513849.R2.H2.R1.H3.lean
-- Defect Hall argument by @pankajarm.

theorem main : H1 → H2 →
    OMA.R_mo_513849_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨j, _hc, hrest⟩
  exact ⟨j, hrest⟩

end OMA.R_mo_513849_R3_H2_R1

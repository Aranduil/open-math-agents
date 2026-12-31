import OMAReductions.R_wp_reduct_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_wp_reduct_R1_H2_R1_H1_R1

open OMA.S_wp_reduct

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → ∀ (ar : Fin m → ℕ) (M : Str m ar ℕ),
    ¬ ((∀ i : Fin m, ar i ≤ 1) ∨
      (∃ (r : ℕ) (c : ℕ → Fin r),
        ∀ σ : Equiv.Perm ℕ, (∀ x, c (σ x) = c x) → IsAut M σ) ∨
      (∃ (k : ℕ) (e : ℕ ≃ ℕ × Fin k),
        ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
          IsAut M σ) ∨
      (∃ e : ℕ ≃ ℕ × ℕ,
        ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
          IsAut M σ) ∨
      (∃ e : ℕ ≃ ℚ,
        ∀ σ : Equiv.Perm ℕ, (∀ x y, e x < e y ↔ e (σ x) < e (σ y)) → IsAut M σ)) →
    Homogeneous M → FinitelyBounded M →
      {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧ ∀ σ, IsAut M σ → σ ∈ H}.Finite

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ∀ (ar : Fin m → ℕ) (M : Str m ar ℕ),
    ¬ ((∀ i : Fin m, ar i ≤ 1) ∨
      (∃ (r : ℕ) (c : ℕ → Fin r),
        ∀ σ : Equiv.Perm ℕ, (∀ x, c (σ x) = c x) → IsAut M σ) ∨
      (∃ (k : ℕ) (e : ℕ ≃ ℕ × Fin k),
        ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
          IsAut M σ) ∨
      (∃ e : ℕ ≃ ℕ × ℕ,
        ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
          IsAut M σ) ∨
      (∃ e : ℕ ≃ ℚ,
        ∀ σ : Equiv.Perm ℕ, (∀ x y, e x < e y ↔ e (σ x) < e (σ y)) → IsAut M σ)) →
    Homogeneous M → FinitelyBounded M →
      {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧ ∀ σ, IsAut M σ → σ ∈ H}.Finite

theorem main : H1 → H2 → OMA.R_wp_reduct_R1_H2_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_reduct_R1_H2_R1_H1_R1

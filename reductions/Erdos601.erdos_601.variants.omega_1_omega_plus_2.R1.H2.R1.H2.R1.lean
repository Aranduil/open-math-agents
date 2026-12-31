import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1

-- Reduction Erdos601.erdos_601.variants.omega_1_omega_plus_2.R1.H2.R1.H2.R1 of step Erdos601.erdos_601.variants.omega_1_omega_plus_2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1

open Ordinal SimpleGraph

/-- First half. -/
def H1 : Prop :=
  ∀ (p : (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType →
      (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType) (d : (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType → ℕ), Function.Injective p → (∀ x, p x ≠ x → d x = d (p x) + 1) →
    (¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      ∀ n, p (f (n + 1)) = f n ∧ f n ≠ f (n + 1)) →
    ∃ s : Set (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      typeLT s = (ω_ 1 ^ (ω + 2) : Ordinal.{0}) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ n : ℕ, p^[n] x ≠ y

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType →
      (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType) (d : (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType → ℕ), ¬ Function.Injective p → (∀ x, p x ≠ x → d x = d (p x) + 1) →
    (¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      ∀ n, p (f (n + 1)) = f n ∧ f n ≠ f (n + 1)) →
    ∃ s : Set (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      typeLT s = (ω_ 1 ^ (ω + 2) : Ordinal.{0}) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ n : ℕ, p^[n] x ≠ y

theorem main : H1 → H2 →
    OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p d
  by_cases hc : Function.Injective p
  · exact @h1 p d hc
  · exact @h2 p d hc

end OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1

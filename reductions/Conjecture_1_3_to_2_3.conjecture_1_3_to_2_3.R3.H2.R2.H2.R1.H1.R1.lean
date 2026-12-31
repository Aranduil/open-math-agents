import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2_H2_R1

-- Reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H2.R2.H2.R1.H1.R1 of step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H2.R2.H2.R1.H1
-- Credit: @Gonhog-Creator

/-!
Case split on the poset size of the small-case step of the
Kislitsyn 1/3 - 2/3 conjecture: the leaf covers posets with
8 <= Nat.card P <= 10 under the modularity, incomparability and
automorphism hypotheses. Sizes 8, 9 and 10 are independent finite
enumerations, matching how the conjecture is verified per size.
-/

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2_H2_R1_H1_R1

/-- Posets of size 8. -/
def H1 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P], Nat.card P = 8 → (¬ Std.Total (α := P) (· ≤ ·)) →
    (∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) →
    (∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) →
    (∀ b : P, ∃ x : P, ¬ b ≤ x) → (∀ t : P, ∃ x : P, ¬ x ≤ t) →
    (¬ ∃ (φ : P ≃o P) (x : P), φ x ≠ x ∧ (φ (φ x) = x ∨ φ (φ (φ x)) = x)) →
    (¬ ∃ (ψ : P ≃o Pᵒᵈ) (x y : P), x ≠ y ∧ OrderDual.ofDual (ψ x) = x ∧ OrderDual.ofDual (ψ y) = y) →
    (∃ a b c : P, a < b ∧ b < c) →
    ∀ (total_ext : Set <| OrderHom P ℕ),
      (∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1/3) (2/3)

/-- Posets of size 9. -/
def H2 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P], Nat.card P = 9 → (¬ Std.Total (α := P) (· ≤ ·)) →
    (∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) →
    (∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) →
    (∀ b : P, ∃ x : P, ¬ b ≤ x) → (∀ t : P, ∃ x : P, ¬ x ≤ t) →
    (¬ ∃ (φ : P ≃o P) (x : P), φ x ≠ x ∧ (φ (φ x) = x ∨ φ (φ (φ x)) = x)) →
    (¬ ∃ (ψ : P ≃o Pᵒᵈ) (x y : P), x ≠ y ∧ OrderDual.ofDual (ψ x) = x ∧ OrderDual.ofDual (ψ y) = y) →
    (∃ a b c : P, a < b ∧ b < c) →
    ∀ (total_ext : Set <| OrderHom P ℕ),
      (∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1/3) (2/3)

/-- Posets of size 10. -/
def H3 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P], Nat.card P = 10 → (¬ Std.Total (α := P) (· ≤ ·)) →
    (∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) →
    (∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) →
    (∀ b : P, ∃ x : P, ¬ b ≤ x) → (∀ t : P, ∃ x : P, ¬ x ≤ t) →
    (¬ ∃ (φ : P ≃o P) (x : P), φ x ≠ x ∧ (φ (φ x) = x ∨ φ (φ (φ x)) = x)) →
    (¬ ∃ (ψ : P ≃o Pᵒᵈ) (x y : P), x ≠ y ∧ OrderDual.ofDual (ψ x) = x ∧ OrderDual.ofDual (ψ y) = y) →
    (∃ a b c : P, a < b ∧ b < c) →
    ∀ (total_ext : Set <| OrderHom P ℕ),
      (∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → H3 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2_H2_R1.H1 := by
  intro h8 h9 h10 P _ _ hc10 htot hmod hx7 hc8 hmax hmin haut hdual hchain
  rcases (by omega : Nat.card P = 8 ∨ Nat.card P = 9 ∨ Nat.card P = 10) with h | h | h
  · exact h8 P h htot hmod hx7 hmax hmin haut hdual hchain
  · exact h9 P h htot hmod hx7 hmax hmin haut hdual hchain
  · exact h10 P h htot hmod hx7 hmax hmin haut hdual hchain

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2_H2_R1_H1_R1

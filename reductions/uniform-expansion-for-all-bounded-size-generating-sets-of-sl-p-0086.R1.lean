import OMAStatements.S_uniform_expansion_for_all_bounded_size_generating_sets_of_sl_p_0086

-- Reduction uniform-expansion-for-all-bounded-size-generating-sets-of-sl-p-0086.R1 of Uniform expansion for all bounded-size generating sets of SL₂ over prime fields
-- Credit: @adavidzh

namespace OMA.R_uniform_expansion_for_all_bounded_size_generating_sets_of_sl_p_0086_R1
open OMA.S_uniform_expansion_for_all_bounded_size_generating_sets_of_sl_p_0086
open Matrix

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
    ∀ S : Finset (SpecialLinearGroup (Fin 2) (ZMod p)), S.card = k →
      Subgroup.closure (S : Set (SpecialLinearGroup (Fin 2) (ZMod p))) = ⊤ →
        ∀ A : Finset (SpecialLinearGroup (Fin 2) (ZMod p)), 0 < A.card →
          2 * A.card ≤ Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) →
            c < (boundary p S A : ℝ) / A.card

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
    ∀ S : Finset (SpecialLinearGroup (Fin 2) (ZMod p)), S.card = k →
      Subgroup.closure (S : Set (SpecialLinearGroup (Fin 2) (ZMod p))) = ⊤ →
        ∀ A : Finset (SpecialLinearGroup (Fin 2) (ZMod p)), 0 < A.card →
          2 * A.card ≤ Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) →
            c < (boundary p S A : ℝ) / A.card

theorem main : H1 → H2 →
    type_of% @OMA.S_uniform_expansion_for_all_bounded_size_generating_sets_of_sl_p_0086.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_uniform_expansion_for_all_bounded_size_generating_sets_of_sl_p_0086_R1

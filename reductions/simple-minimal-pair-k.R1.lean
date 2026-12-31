import OMAStatements.S_simple_minimal_pair_k

-- Reduction simple-minimal-pair-k.R1 of Two complex sequences that are never complex at the same time
-- Credit: @adavidzh

namespace OMA.R_simple_minimal_pair_k_R1
open OMA.S_simple_minimal_pair_k

/-- First half. -/
def H1 : Prop :=
  ∀ (K : List Bool → ℕ), Function.Injective K → IsUniversalK K →
    ∃ (x y : ℕ → Bool) (c : ℕ),
      (∀ n, K (initSeg x n) ≤ K (binary n) + c ∨ K (initSeg y n) ≤ K (binary n) + c) ∧
      ¬ IsSimple K x ∧ ¬ IsSimple K y

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : List Bool → ℕ), ¬ Function.Injective K → IsUniversalK K →
    ∃ (x y : ℕ → Bool) (c : ℕ),
      (∀ n, K (initSeg x n) ≤ K (binary n) + c ∨ K (initSeg y n) ≤ K (binary n) + c) ∧
      ¬ IsSimple K x ∧ ¬ IsSimple K y

theorem main : H1 → H2 →
    type_of% @OMA.S_simple_minimal_pair_k.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K
  by_cases hc : Function.Injective K
  · exact @h1 K hc
  · exact @h2 K hc

end OMA.R_simple_minimal_pair_k_R1

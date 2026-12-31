-- corrects: mo-514914
import Mathlib

/-!
Logarithmic diameter for SL(2,p).
Source: https://mathoverflow.net/questions/514914
Formalization: AI-generated

Question 1 only. One absolute constant works for every prime and every
generating set. We use the undirected Cayley graph, allowing each generator
and its inverse. Questions 1b and 2 concern extremal examples and other groups.
-/

namespace OMA.S_mo_514914_c2

abbrev SL2 (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

theorem main : ∃ C : ℝ, 0 < C ∧
    ∀ p : ℕ, p.Prime → ∀ S : Set (SL2 p), Subgroup.closure S = ⊤ →
      ∀ g : SL2 p, ∃ word : List (SL2 p), (∀ x ∈ word, x ∈ S ∨ x⁻¹ ∈ S) ∧
        word.prod = g ∧ (word.length : ℝ) ≤ C * Real.log (Nat.card (SL2 p) : ℝ) := by
  sorry

end OMA.S_mo_514914_c2

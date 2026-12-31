import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1_H1_R1

/-!
Bisect H1 at M = 150.
-/

namespace OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 150 → ∀ (_ : NeZero M) (W K : Finset (ZMod M)),
    0 < W.card → K.card = W.card →
    (∀ ξ₁ ∈ K, ∀ ξ₂ ∈ K, ξ₁ ≠ ξ₂ →
      ∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I *
        (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (w.val : ℝ) / (M : ℝ))) = 0) →
    ∃ C : Finset (ZMod M), ∀ m : ZMod M,
      ∃! q : {w // w ∈ W} × {c // c ∈ C}, q.1.1 + q.2.1 = m

def H2 : Prop :=
  ∀ M : ℕ, 150 < M → M ≤ 300 → ∀ (_ : NeZero M) (W K : Finset (ZMod M)),
    0 < W.card → K.card = W.card →
    (∀ ξ₁ ∈ K, ∀ ξ₂ ∈ K, ξ₁ ≠ ξ₂ →
      ∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I *
        (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (w.val : ℝ) / (M : ℝ))) = 0) →
    ∃ C : Finset (ZMod M), ∀ m : ZMod M,
      ∃! q : {w // w ∈ W} × {c // c ∈ C}, q.1.1 + q.2.1 = m

theorem main : H1 → H2 → OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 M hhi
  by_cases h : M ≤ 150
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1_H1_R1_H1_R1

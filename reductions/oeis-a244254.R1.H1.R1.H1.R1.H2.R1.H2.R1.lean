import OMAReductions.R_oeis_a244254_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at L = 1200.
-/

namespace OMA.R_oeis_a244254_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ L : ℕ, 600 < L → L ≤ 1200 → ∃ k ≥ L, ∀ a < k.factorial,
    k.factorial.Coprime a → k.factorial.Coprime (a + 10) →
    ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ x.Prime ∧ (x + 10).Prime

def H2 : Prop :=
  ∀ L : ℕ, 1200 < L → ∃ k ≥ L, ∀ a < k.factorial,
    k.factorial.Coprime a → k.factorial.Coprime (a + 10) →
    ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ x.Prime ∧ (x + 10).Prime

theorem main : H1 → H2 → OMA.R_oeis_a244254_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 L hlo
  by_cases h : L ≤ 1200
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_oeis_a244254_R1_H1_R1_H1_R1_H2_R1_H2_R1

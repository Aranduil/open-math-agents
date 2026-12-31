import OMAReductions.R_oeis_a244254_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at L = 450.
-/

namespace OMA.R_oeis_a244254_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ L : ℕ, 300 < L → L ≤ 450 → ∃ k ≥ L, ∀ a < k.factorial,
    k.factorial.Coprime a → k.factorial.Coprime (a + 10) →
    ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ x.Prime ∧ (x + 10).Prime

def H2 : Prop :=
  ∀ L : ℕ, 450 < L → L ≤ 600 → ∃ k ≥ L, ∀ a < k.factorial,
    k.factorial.Coprime a → k.factorial.Coprime (a + 10) →
    ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ x.Prime ∧ (x + 10).Prime

theorem main : H1 → H2 → OMA.R_oeis_a244254_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 L hlo hhi
  by_cases h : L ≤ 450
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a244254_R1_H1_R1_H1_R1_H2_R1_H1_R1

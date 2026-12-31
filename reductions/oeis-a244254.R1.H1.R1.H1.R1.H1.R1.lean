import OMAReductions.R_oeis_a244254_R1_H1_R1_H1_R1

/-!
Bisect H1 at L = 150.
-/

namespace OMA.R_oeis_a244254_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 150 → ∃ k ≥ L, ∀ a < k.factorial,
    k.factorial.Coprime a → k.factorial.Coprime (a + 10) →
    ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ x.Prime ∧ (x + 10).Prime

def H2 : Prop :=
  ∀ L : ℕ, 150 < L → L ≤ 300 → ∃ k ≥ L, ∀ a < k.factorial,
    k.factorial.Coprime a → k.factorial.Coprime (a + 10) →
    ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ x.Prime ∧ (x + 10).Prime

theorem main : H1 → H2 → OMA.R_oeis_a244254_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 L hhi
  by_cases h : L ≤ 150
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a244254_R1_H1_R1_H1_R1_H1_R1

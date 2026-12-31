import OMAReductions.R_oeis_a244254_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_oeis_a244254_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m d : ℕ, m ≤ 75 → 2 ≤ m → d = (m + 1).factorial * (2 * (m + 1).factorial + 1) →
    ∀ L : ℕ, ∃ k ≥ L, ∀ a < k.factorial,
      (∀ i ≤ m, k.factorial.Coprime (a + i * d)) →
      ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ ∀ i ≤ m, (x + i * d).Prime

def H2 : Prop :=
  ∀ m d : ℕ, 75 < m → m ≤ 150 → 2 ≤ m → d = (m + 1).factorial * (2 * (m + 1).factorial + 1) →
    ∀ L : ℕ, ∃ k ≥ L, ∀ a < k.factorial,
      (∀ i ≤ m, k.factorial.Coprime (a + i * d)) →
      ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ ∀ i ≤ m, (x + i * d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a244254_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m d hhi
  by_cases h : m ≤ 75
  · exact h1 m d h
  · exact h2 m d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a244254_R1_H1_R1_H2_R1_H1_R1_H1_R1

import OMAReductions.R_oeis_a284189_R1_H3_R1_H1_R1

/-!
Bisect H1 at n₀ = 75.
-/

namespace OMA.R_oeis_a284189_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a284189

def H1 : Prop :=
  ∀ n₀ k₀ : ℕ, n₀ ≤ 75 → 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
    ∃! t : ℕ, (pos t).2 = k₀ ∧ p ∣ val t

def H2 : Prop :=
  ∀ n₀ k₀ : ℕ, 75 < n₀ → n₀ ≤ 150 → 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
    ∃! t : ℕ, (pos t).2 = k₀ ∧ p ∣ val t

theorem main : H1 → H2 → OMA.R_oeis_a284189_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 n₀ k₀ hhi
  by_cases h : n₀ ≤ 75
  · exact h1 n₀ k₀ h
  · exact h2 n₀ k₀ (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a284189_R1_H3_R1_H1_R1_H1_R1

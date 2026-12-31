import OMAReductions.R_oeis_a181715_R1_H1_R1_H1_R1

/-!
Bisect H1 at s = 150.
-/

namespace OMA.R_oeis_a181715_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 150 → ∀ (a b : Fin s → ℕ), (∀ i : Fin s, 0 < a i) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ i : Fin s, ¬ q ∣ a i * n + b i) →
    Set.Infinite {n : ℕ | ∀ i : Fin s, Nat.Prime (a i * n + b i)}

def H2 : Prop :=
  ∀ s : ℕ, 150 < s → s ≤ 300 → ∀ (a b : Fin s → ℕ), (∀ i : Fin s, 0 < a i) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ i : Fin s, ¬ q ∣ a i * n + b i) →
    Set.Infinite {n : ℕ | ∀ i : Fin s, Nat.Prime (a i * n + b i)}

theorem main : H1 → H2 → OMA.R_oeis_a181715_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 s hhi
  by_cases h : s ≤ 150
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a181715_R1_H1_R1_H1_R1_H1_R1

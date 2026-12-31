import OMAReductions.R_mo_195995_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_mo_195995_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∀ (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ a i * t + b i) →
    Set.Infinite {t : ℕ | ∀ i, (a i * t + b i).Prime}

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∀ (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ a i * t + b i) →
    Set.Infinite {t : ℕ | ∀ i, (a i * t + b i).Prime}

theorem main : H1 → H2 → OMA.R_mo_195995_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_195995_R1_H2_R1_H1_R1_H1_R1

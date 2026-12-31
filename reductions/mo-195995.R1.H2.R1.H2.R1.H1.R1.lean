import OMAReductions.R_mo_195995_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_195995_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n M : ℕ, n ≤ 150 → ∀ (c : Fin n → ℕ), 0 < M →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ M * t + c i) →
    Set.Infinite {t : ℕ | ∀ i, (M * t + c i).Prime}

def H2 : Prop :=
  ∀ n M : ℕ, 150 < n → n ≤ 300 → ∀ (c : Fin n → ℕ), 0 < M →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ M * t + c i) →
    Set.Infinite {t : ℕ | ∀ i, (M * t + c i).Prime}

theorem main : H1 → H2 → OMA.R_mo_195995_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n M hhi
  by_cases h : n ≤ 150
  · exact h1 n M h
  · exact h2 n M (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_195995_R1_H2_R1_H2_R1_H1_R1

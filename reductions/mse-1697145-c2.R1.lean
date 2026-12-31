import OMAStatements.S_mse_1697145_c2

namespace OMA.R_mse_1697145_c2_R1

open OMA.S_mse_1697145_c2

def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a → Odd a → ∀ k : ℕ, Odd k → Set.Finite {n : ℕ | (k * a ^ n + 1).Prime}

def H2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → Even a → a % 3 = 1 → ∀ k : ℕ, Odd k → k % 3 = 2 →
    Set.Finite {n : ℕ | (k * a ^ n + 1).Prime}

def H3 : Prop :=
  ∀ a : ℕ, 2 ≤ a → Even a → ∀ k : ℕ, Odd k → ¬ (a % 3 = 1 ∧ k % 3 = 2) →
    Set.Finite {n : ℕ | (k * a ^ n + 1).Prime}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_1697145_c2.main := by
  intro h1 h2 h3 a ha k hk
  rcases Nat.even_or_odd a with he | ho
  · by_cases hmod : a % 3 = 1 ∧ k % 3 = 2
    · exact h2 a ha he hmod.1 k hk hmod.2
    · exact h3 a ha he k hk hmod
  · exact h1 a ha ho k hk

end OMA.R_mse_1697145_c2_R1

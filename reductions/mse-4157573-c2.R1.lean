import OMAStatements.S_mse_4157573_c2

namespace OMA.R_mse_4157573_c2_R1

open OMA.S_mse_4157573_c2

def H1 : Prop :=
  ∀ (p k m : ℕ), p.Prime → p % 4 = 1 → k % 4 = 1 → Nat.Coprime p m →
    Odd (p ^ k * m ^ 2) → Nat.Perfect (p ^ k * m ^ 2) → m ^ 2 - p ^ k ≠ 6

def H2 : Prop :=
  ∀ (p k m : ℕ), p.Prime → p % 4 = 1 → k % 4 = 1 → Nat.Coprime p m →
    Odd (p ^ k * m ^ 2) → Nat.Perfect (p ^ k * m ^ 2) → ¬ 3 ∣ m → m ^ 2 - p ^ k ≠ 6 →
    ¬ (Even (m ^ 2 - p ^ k) ∧ Nat.Perfect (m ^ 2 - p ^ k))

def H3 : Prop :=
  ∀ (p k m : ℕ), p.Prime → p % 4 = 1 → k % 4 = 1 → Nat.Coprime p m →
    Odd (p ^ k * m ^ 2) → Nat.Perfect (p ^ k * m ^ 2) → 3 ∣ m → m ^ 2 - p ^ k ≠ 6 →
    ¬ (Even (m ^ 2 - p ^ k) ∧ Nat.Perfect (m ^ 2 - p ^ k))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_4157573_c2.main := by
  intro h1 h2 h3 p k m hp hp4 hk4 hcop hodd hperf
  have hne6 := h1 p k m hp hp4 hk4 hcop hodd hperf
  by_cases h3m : 3 ∣ m
  · exact h3 p k m hp hp4 hk4 hcop hodd hperf h3m hne6
  · exact h2 p k m hp hp4 hk4 hcop hodd hperf h3m hne6

end OMA.R_mse_4157573_c2_R1

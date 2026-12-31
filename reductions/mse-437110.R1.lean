import OMAStatements.S_mse_437110

namespace OMA.R_mse_437110_R1

open OMA.S_mse_437110

def H1 : Prop :=
  ∀ x : ℕ, Odd x → (∀ d ∈ Nat.digits 10 (x ^ 2), d = 0 ∨ d = 1) →
    x ^ 2 % 10 = 1

def H2 : Prop :=
  ∀ x : ℕ, Odd x → (∀ d ∈ Nat.digits 10 (x ^ 2), d = 0 ∨ d = 1) →
    x % 50 = 1 ∨ x % 50 = 49

def H3 : Prop :=
  ∃ x : ℕ, 1 < x ∧ (x % 50 = 1 ∨ x % 50 = 49) ∧
    ∀ d ∈ Nat.digits 10 (x ^ 2), d = 0 ∨ d = 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_437110.main := by
  intro _h1 _h2 h3
  obtain ⟨x, hx1, hmod, hdig⟩ := h3
  have hodd : Odd x := by
    rw [Nat.odd_iff]
    omega
  exact ⟨x, hodd, hx1, hdig⟩

end OMA.R_mse_437110_R1

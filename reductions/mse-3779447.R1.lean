import OMAStatements.S_mse_3779447

namespace OMA.R_mse_3779447_R1

open ArithmeticFunction OMA.S_mse_3779447

def H1 : Prop :=
  ∀ x : ℕ, Odd x → Odd (sigma 1 (x ^ 2))

def H2 : Prop :=
  ∀ x : ℕ, Odd x → x ≤ 15 → sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

def H3 : Prop :=
  ∃ x : ℕ, Odd x ∧ 15 < x ∧ Odd (sigma 1 (x ^ 2)) ∧
    sigma 1 (sigma 1 (x ^ 2)) = 2 * x * sigma 1 x

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_3779447.main := by
  intro _h1 _h2 h3
  obtain ⟨x, hodd, _hgt, _hsodd, heq⟩ := h3
  exact ⟨x, hodd, heq⟩

end OMA.R_mse_3779447_R1

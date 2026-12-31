import OMAStatements.S_mse_2012619

namespace OMA.R_mse_2012619_R1

open OMA.S_mse_2012619

def H1 : Prop :=
  ∀ k : ℕ,
    (3 : ℤ) ^ k - (2 : ℤ) ^ k * ⌊(3 / 2 : ℝ) ^ k⌋ > (2 : ℤ) ^ k - ⌊(3 / 2 : ℝ) ^ k⌋ - 2 ↔
      ((3 ^ k) % (2 ^ k) : ℤ) > (2 : ℤ) ^ k - ((3 ^ k) / (2 ^ k) : ℤ) - 2

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 12 →
    ¬ (((3 ^ k) % (2 ^ k) : ℤ) > (2 : ℤ) ^ k - ((3 ^ k) / (2 ^ k) : ℤ) - 2)

def H3 : Prop :=
  ∃ k : ℕ, 13 ≤ k ∧
    ((3 ^ k) % (2 ^ k) : ℤ) > (2 : ℤ) ^ k - ((3 ^ k) / (2 ^ k) : ℤ) - 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_2012619.main := by
  intro h1 _h2 h3
  obtain ⟨k, hk, hineq⟩ := h3
  exact ⟨k, by omega, (h1 k).mpr hineq⟩

end OMA.R_mse_2012619_R1

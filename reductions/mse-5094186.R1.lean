import OMAStatements.S_mse_5094186

namespace OMA.R_mse_5094186_R1

open OMA.S_mse_5094186

def H1 : Prop :=
  (∀ B N : ℕ, ∃ n ≥ N, B < recordSize (n + 1) - recordSize n) →
    ¬ ∃ N : ℕ, ∀ k : ℕ, recordSize (N + k) = recordSize N + 2 * k

def H2 : Prop :=
  {n : ℕ | IsRecord n}.Infinite

def H3 : Prop :=
  {n : ℕ | IsRecord n}.Infinite →
    ∀ B N : ℕ, ∃ n ≥ N, B < recordSize (n + 1) - recordSize n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_5094186.main := by
  intro h1 h2 h3
  have hc2 := h3 h2
  exact ⟨h1 hc2, hc2⟩

end OMA.R_mse_5094186_R1

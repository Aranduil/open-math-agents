import OMAStatements.S_mse_4946715

namespace OMA.R_mse_4946715_R1

open OMA.S_mse_4946715

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 0 < f n

def H2 : Prop :=
  ∀ n : ℕ, (∀ M : ℕ, ∃ j : ℕ, M < f^[j] n) ↔ Set.Infinite (Set.range fun j : ℕ => f^[j] n)

def H3 : Prop :=
  ∃ n : ℕ, 0 < n ∧ (∀ j : ℕ, 0 < f^[j] n) ∧ Set.Infinite (Set.range fun j : ℕ => f^[j] n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_4946715.main := by
  intro _h1 h2 h3
  obtain ⟨n, hn, _hpos, hinf⟩ := h3
  exact ⟨n, hn, (h2 n).mpr hinf⟩

end OMA.R_mse_4946715_R1

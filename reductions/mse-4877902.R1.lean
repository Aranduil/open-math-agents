import OMAStatements.S_mse_4877902

namespace OMA.R_mse_4877902_R1

open OMA.S_mse_4877902

def H1 : Prop :=
  IsHighlyComposite 1 ∧ IsHighlyComposite 2 ∧ IsHighlyComposite 4 ∧ IsHighlyComposite 6

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → IsHighlyComposite n → Even n

def H3 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (IsHighlyComposite (p - 1) ∨ IsHighlyComposite (p + 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_4877902.main := by
  intro _h1 _h2 h3
  refine Set.infinite_of_not_bddAbove ?_
  intro ⟨M, hM⟩
  obtain ⟨p, hgt, hp, hhc⟩ := h3 M
  exact not_lt_of_ge (hM ⟨hp, hhc⟩) hgt

end OMA.R_mse_4877902_R1

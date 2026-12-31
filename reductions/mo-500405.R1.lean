import OMAStatements.S_mo_500405

namespace OMA.R_mo_500405_R1

open OMA.S_mo_500405

def H1 : Prop :=
  ∀ p k : ℕ, irregularIndex p k → 5 ≤ p

def H2 : Prop :=
  ∀ k : ℕ, ¬ irregularIndex 5 k

def H3 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N < p → p.Prime → 5 < p →
    (∃ k, irregularIndex p k) → certificate p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_500405.main := by
  intro h1 h2 h3
  obtain ⟨N, hN⟩ := h3
  refine ⟨max N 5, ?_⟩
  intro p hp hprime ⟨k, hk⟩
  have hge5 : 5 ≤ p := h1 p k hk
  have hgt5 : 5 < p := lt_of_le_of_lt (le_max_right N 5) hp
  exact hN p (lt_of_le_of_lt (le_max_left N 5) hp) hprime hgt5 ⟨k, hk⟩

end OMA.R_mo_500405_R1

import OMAStatements.S_arxiv_2502_00122

namespace OMA.R_arxiv_2502_00122_R1

open OMA.S_arxiv_2502_00122

def H1 : Prop :=
  ∃ scales : Set ℝ, scales.Countable ∧ scales ⊆ Set.Ioo 0 Real.pi ∧
    ∀ r ∈ Set.Ioo 0 Real.pi, ∃ s ∈ scales,
      Nonempty (ContinuousMap.HomotopyEquiv (Realization 1 r) (Realization 1 s))

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ scales : Set ℝ, scales.Countable ∧ scales ⊆ Set.Ioo 0 Real.pi ∧
      ∀ r ∈ Set.Ioo 0 Real.pi, ∃ s ∈ scales,
        Nonempty (ContinuousMap.HomotopyEquiv (Realization n r) (Realization n s))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_00122.main := by
  intro hn1 hn2 n hn
  by_cases h1 : n = 1
  · subst h1
    exact hn1
  · exact hn2 n (by omega)

end OMA.R_arxiv_2502_00122_R1

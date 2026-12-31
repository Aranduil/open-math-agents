import OMAStatements.S_mo_400612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  have key : ∀ n ∈ Finset.Icc 2 25, ∀ m ∈ Finset.Icc 1 n, ¬ (2 ^ n - 1) ∣ (3 ^ m - 1) := by
    decide +kernel
  intro n m h2 h25 h1 hd
  by_contra hc
  exact key n (Finset.mem_Icc.2 ⟨h2, h25⟩) m (Finset.mem_Icc.2 ⟨h1, by omega⟩) hd

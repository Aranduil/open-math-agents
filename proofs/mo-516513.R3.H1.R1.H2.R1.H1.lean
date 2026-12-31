import OMAReductions.R_mo_516513_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_516513_R3_H1_R1_H2_R1_H1

open Finset Nat

private abbrev NotAbundant (n : ℕ) : Prop :=
  ∑ d ∈ n.properDivisors, d ≤ n

private theorem chunk1 : ∀ k < 50, NotAbundant (2 * k + 301) := by decide +kernel
private theorem chunk2 : ∀ k < 50, NotAbundant (2 * k + 401) := by decide +kernel
private theorem chunk3 : ∀ k < 50, NotAbundant (2 * k + 501) := by decide +kernel

theorem no_odd_abundant {n : ℕ} (hlo : 300 < n) (hhi : n ≤ 600) (hodd : Odd n) :
    NotAbundant n := by
  rcases hodd with ⟨m, rfl⟩
  by_cases h1 : m < 200
  · have h := chunk1 (m - 150) (by omega)
    have heq : 2 * (m - 150) + 301 = 2 * m + 1 := by omega
    rwa [heq] at h
  · by_cases h2 : m < 250
    · have h := chunk2 (m - 200) (by omega)
      have heq : 2 * (m - 200) + 401 = 2 * m + 1 := by omega
      rwa [heq] at h
    · have h := chunk3 (m - 250) (by omega)
      have heq : 2 * (m - 250) + 501 = 2 * m + 1 := by omega
      rwa [heq] at h

end OMA.P_mo_516513_R3_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_516513_R3_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hab
  unfold OMA.S_mo_516513.IsAbundant at hab
  have hnot := OMA.P_mo_516513_R3_H1_R1_H2_R1_H1.no_odd_abundant hlo hhi hodd
  exact False.elim (not_lt_of_ge hnot hab)

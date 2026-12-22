import OMAReductions.R_oeis_a072669_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a072669_R1_H1_R1.H1 := by
  intro htail
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  by_cases hlt : B < 100361
  · have hw : 100361 ∈ {n : ℕ | n.Prime ∧ (n + 2).Prime ∧ (2 * n + 1).Prime} :=
      ⟨by norm_num, by norm_num, by norm_num⟩
    have hle := hB hw
    omega
  · obtain ⟨n, hgt, hn⟩ := htail B (by omega)
    have hle := hB hn
    omega

import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H4_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R2.H4.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R2.H4.R1.H2
-- Credit: @adavidzh

open Function Finset CollatzConjecture

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H4_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 3149150839155122112940 ≤ n → 355504839929 ≤ k → collatzStep^[k] n = n →
    let S := (range k).image (fun i => collatzStep^[i] n)
    let O := (S.filter (fun z => z%2=1)).card
    let E := (S.filter (fun z => ¬z%2=1)).card
    137528045312 ≤ O → 217976794617 ≤ E →
    103768467013*O < 65470613321*E → 72057431991*E < 114208327604*O →
    2^E * 3149150839155122112940000000^O ≤ 9447452517465366338820722533^O → ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 3149150839155122112940 ≤ n → 355504839929 ≤ k → collatzStep^[k] n = n →
    let S := (range k).image (fun i => collatzStep^[i] n)
    let O := (S.filter (fun z => z%2=1)).card
    let E := (S.filter (fun z => ¬z%2=1)).card
    137528045312 ≤ O → 217976794617 ≤ E →
    103768467013*O < 65470613321*E → 72057431991*E < 114208327604*O →
    2^E * 3149150839155122112940000000^O ≤ 9447452517465366338820722533^O → ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H4_R1_H2_R1

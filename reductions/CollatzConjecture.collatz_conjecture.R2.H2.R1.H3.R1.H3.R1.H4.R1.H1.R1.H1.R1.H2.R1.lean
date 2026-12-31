import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 50000 ≤ n → n % 8192 ∈ ([91, 111, 319, 415, 447, 603, 767, 795, 831, 871, 895, 1115, 1343] : List ℕ) → n % 3 ≠ 2 →
    (let p := (fun p : ℕ × ℕ × ℕ × ℕ =>
      if p.1 % 2 = 1 ∨ p.2.2.1 < p.2.2.2 then p
      else if p.2.1 % 2 = 0 then (p.1 / 2, p.2.1 / 2, p.2.2.1, 2 * p.2.2.2)
      else (3 * p.1, 3 * p.2.1 + 1, 3001 * p.2.2.1, 1000 * p.2.2.2))^[256]
        (2 ^ 100, n % 2 ^ 100, 1, 1)
     p.2.2.2 ≤ p.2.2.1) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 50000 ≤ n → n % 8192 ∈ ([91, 111, 319, 415, 447, 603, 767, 795, 831, 871, 895, 1115, 1343] : List ℕ) → n % 3 ≠ 2 →
    (let p := (fun p : ℕ × ℕ × ℕ × ℕ =>
      if p.1 % 2 = 1 ∨ p.2.2.1 < p.2.2.2 then p
      else if p.2.1 % 2 = 0 then (p.1 / 2, p.2.1 / 2, p.2.2.1, 2 * p.2.2.2)
      else (3 * p.1, 3 * p.2.1 + 1, 3001 * p.2.2.1, 1000 * p.2.2.2))^[256]
        (2 ^ 100, n % 2 ^ 100, 1, 1)
     p.2.2.2 ≤ p.2.2.1) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

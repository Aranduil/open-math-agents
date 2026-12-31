import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1

open CollatzConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 50000 ≤ n →
    n % 1024 ∈ ([463, 487, 495, 623, 719, 839, 927, 1023] : List ℕ) →
    n % 8192 ∉ ([463, 623, 719, 1647, 2975, 3559, 3911, 4559, 5023, 5607, 5615, 5743, 5959, 6047, 6607, 6631, 6983, 7071, 7631, 7655, 7791, 8007] : List ℕ) →
    n % 32768 ∉ ([839, 2767, 9679, 9711, 10055, 10735, 10863, 11079, 13007, 14031, 16287, 16871, 18895, 19919, 20079, 21103, 25503, 26087, 26527, 27111, 32239] : List ℕ) →
    n % 65536 ∉ ([1519, 2671, 2887, 3535, 3695, 4815, 5583, 6639, 8095, 9119, 9935, 10727, 11727, 11887, 12775, 15855, 17223, 17311, 18919, 19151, 24047, 25415, 25599, 26063, 26439, 27119, 27343, 30415, 33255, 34255, 34631, 35279, 35311, 37487, 38607, 39535, 41447, 42471, 42911, 43471, 44959, 45679, 50663, 51103, 57839, 58863, 60015, 60231, 60911, 61135, 62159, 62279, 64207, 65439] : List ℕ) →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

set_option maxRecDepth 100000 in

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 50000 ≤ n →
    n % 1024 ∈ ([463, 487, 495, 623, 719, 839, 927, 1023] : List ℕ) →
    n % 8192 ∉ ([463, 623, 719, 1647, 2975, 3559, 3911, 4559, 5023, 5607, 5615, 5743, 5959, 6047, 6607, 6631, 6983, 7071, 7631, 7655, 7791, 8007] : List ℕ) →
    n % 32768 ∉ ([839, 2767, 9679, 9711, 10055, 10735, 10863, 11079, 13007, 14031, 16287, 16871, 18895, 19919, 20079, 21103, 25503, 26087, 26527, 27111, 32239] : List ℕ) →
    n % 65536 ∉ ([1519, 2671, 2887, 3535, 3695, 4815, 5583, 6639, 8095, 9119, 9935, 10727, 11727, 11887, 12775, 15855, 17223, 17311, 18919, 19151, 24047, 25415, 25599, 26063, 26439, 27119, 27343, 30415, 33255, 34255, 34631, 35279, 35311, 37487, 38607, 39535, 41447, 42471, 42911, 43471, 44959, 45679, 50663, 51103, 57839, 58863, 60015, 60231, 60911, 61135, 62159, 62279, 64207, 65439] : List ℕ) →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

set_option maxRecDepth 100000 in

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1

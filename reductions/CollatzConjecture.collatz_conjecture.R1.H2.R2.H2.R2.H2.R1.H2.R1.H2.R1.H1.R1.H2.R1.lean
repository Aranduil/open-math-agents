import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (u v : Nat), u % 2 = 0 → u % 2 ≠ 0 → 0 < u → 0 < v → v < u → 5 * v < 4 * u → 2 * u < 41 * v → u ≤ 2 * v → v ≤ 94 →
  ∀ bs : List Nat , bs.length + 1 = 665 * u + 2301 * v → bs.sum + 1 = 1054 * u + 3647 * v →
  ( ∀ b ∈ bs , 1 ≤ b) → ∀ x : Nat , 1048576 ≤ x → x % 2 = 1 →
  (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 ≠
    ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x

/-- Second half. -/
def H2 : Prop :=
  ∀ (u v : Nat), u % 2 ≠ 0 → u % 2 ≠ 0 → 0 < u → 0 < v → v < u → 5 * v < 4 * u → 2 * u < 41 * v → u ≤ 2 * v → v ≤ 94 →
  ∀ bs : List Nat , bs.length + 1 = 665 * u + 2301 * v → bs.sum + 1 = 1054 * u + 3647 * v →
  ( ∀ b ∈ bs , 1 ≤ b) → ∀ x : Nat , 1048576 ≤ x → x % 2 = 1 →
  (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 ≠
    ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro u v
  by_cases hc : u % 2 = 0
  · exact @h1 u v hc
  · exact @h2 u v hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

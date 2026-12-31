import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (bs : List ℕ), Nonempty (List ℕ) → let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    3 ≤ bs.length → (∀ d ∈ bs, 1 ≤ d) → 0 < D → ¬ D ∣ C

/-- Second half. -/
def H2 : Prop :=
  ∀ (bs : List ℕ), ¬ Nonempty (List ℕ) → let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    3 ≤ bs.length → (∀ d ∈ bs, 1 ≤ d) → 0 < D → ¬ D ∣ C

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro bs
  by_cases hc : Nonempty (List ℕ)
  · exact @h1 bs hc
  · exact @h2 bs hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R1

import OMAReductions.R_Erdos257_erdos_257_R2

-- Reduction Erdos257.erdos_257.R2.H2.R1 of step Erdos257.erdos_257.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos257_erdos_257_R2_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (A : Set ℕ), A.Nonempty → (A ∩ {n : ℕ | Even n}).Finite → (A ∩ {n : ℕ | Odd n}).Infinite →
    Irrational (∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Set ℕ), ¬ A.Nonempty → (A ∩ {n : ℕ | Even n}).Finite → (A ∩ {n : ℕ | Odd n}).Infinite →
    Irrational (∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1))

theorem main : H1 → H2 →
    OMA.R_Erdos257_erdos_257_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A.Nonempty
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos257_erdos_257_R2_H2_R1

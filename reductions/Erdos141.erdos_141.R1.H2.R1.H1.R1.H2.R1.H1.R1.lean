import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos141.erdos_141.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step Erdos141.erdos_141.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R1_H2_R1_H1_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k ≤ 300 → ∀ (L : List (ℕ × ℕ)) (q j : ℕ),
    11 ≤ k → q.Prime → j < q →
    (∀ c ∈ L, c.1.Prime ∧ c.1 < q) →
    (∀ i < k, ¬ q ∣ (q - j + i * k.factorial)) →
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      (∀ i < k, (p + i * k.factorial).Prime)) →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      q ∣ (p + j) ∧ (∀ i < k, (p + i * k.factorial).Prime)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k ≤ 300 → ∀ (L : List (ℕ × ℕ)) (q j : ℕ),
    11 ≤ k → q.Prime → j < q →
    (∀ c ∈ L, c.1.Prime ∧ c.1 < q) →
    (∀ i < k, ¬ q ∣ (q - j + i * k.factorial)) →
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      (∀ i < k, (p + i * k.factorial).Prime)) →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      q ∣ (p + j) ∧ (∀ i < k, (p + i * k.factorial).Prime)

theorem main : H1 → H2 →
    OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R1_H2_R1_H1_R1

import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1_H2_R1

-- Reduction Erdos1158.erdos_1158.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos1158.erdos_1158.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (t r : ℕ), t % 2 = 0 → t % 2 ≠ 0 → 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →
    ∀ s : ℕ, 1 ≤ s → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
    let d := r ^ (t - 1)
    let v := 2 ^ (q * (s * d))
    ∃ E : Finset (Finset (Fin v)), (∀ e ∈ E, e.card = t) ∧
    ∃ C : Finset (Fin t × Fin r ↪ Fin v),
      (∀ f : Fin t × Fin r ↪ Fin v,
        (∀ a : Fin t → Fin r, (Finset.univ.image fun i => f (i, a i)) ∈ E) → f ∈ C) ∧
      2 ^ (q * (t * s * d - s - d)) + C.card ≤ E.card

/-- Second half. -/
def H2 : Prop :=
  ∀ (t r : ℕ), t % 2 ≠ 0 → t % 2 ≠ 0 → 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →
    ∀ s : ℕ, 1 ≤ s → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
    let d := r ^ (t - 1)
    let v := 2 ^ (q * (s * d))
    ∃ E : Finset (Finset (Fin v)), (∀ e ∈ E, e.card = t) ∧
    ∃ C : Finset (Fin t × Fin r ↪ Fin v),
      (∀ f : Fin t × Fin r ↪ Fin v,
        (∀ a : Fin t → Fin r, (Finset.univ.image fun i => f (i, a i)) ∈ E) → f ∈ C) ∧
      2 ^ (q * (t * s * d - s - d)) + C.card ≤ E.card

theorem main : H1 → H2 →
    OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro t r
  by_cases hc : t % 2 = 0
  · exact @h1 t r hc
  · exact @h2 t r hc

end OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1_H2_R1_H2_R1

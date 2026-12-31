import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R2_H1_R1_H1_R1

-- Reduction Green37.green_37_lower_bound.R1.H1.R2.H1.R1.H1.R1.H2.R1 of step Green37.green_37_lower_bound.R1.H1.R2.H1.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Green37_green_37_lower_bound_R1_H1_R2_H1_R1_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 2 ≤ n → n ≤ 302 → ∃ k : ℕ, 0 < k ∧ ∃ t₀ : ℕ,
    ∀ t : ℕ, t₀ ≤ t → ∀ S : Finset (ZMod (2 ^ (t + 1))),
      (∀ d : ZMod (2 ^ (t + 1)), Odd d.val →
        ∃ a : ZMod (2 ^ (t + 1)), ∀ j : ℕ, j < k → a + j • d ∈ S) →
      (2 ^ (t + 1)) ^ n ≤ S.card ^ (n + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 2 ≤ n → n ≤ 302 → ∃ k : ℕ, 0 < k ∧ ∃ t₀ : ℕ,
    ∀ t : ℕ, t₀ ≤ t → ∀ S : Finset (ZMod (2 ^ (t + 1))),
      (∀ d : ZMod (2 ^ (t + 1)), Odd d.val →
        ∃ a : ZMod (2 ^ (t + 1)), ∀ j : ℕ, j < k → a + j • d ∈ S) →
      (2 ^ (t + 1)) ^ n ≤ S.card ^ (n + 1)

theorem main : H1 → H2 →
    OMA.R_Green37_green_37_lower_bound_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_Green37_green_37_lower_bound_R1_H1_R2_H1_R1_H1_R1_H2_R1

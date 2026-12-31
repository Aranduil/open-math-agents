import OMAReductions.R_oeis_a273568_R1_H2_R1

namespace OMA.R_oeis_a273568_R1_H2_R1_H2_R1

/-- Continuation of the exact finite interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 5000 →
    ∃ w x y z : ℤ, w^2 + x^2 + y^2 + z^2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      ∃ m : ℕ, w + x + 2*y - 4*z = 2 * (m : ℤ)^3

/-- The unbounded cases after removing certified sixth-power multiples
    and the values with a zero cube. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    (¬ ∃ s t : ℕ, 450 < s ∧ s ≤ 5000 ∧ 1 ≤ t ∧ n = s*t^6) →
    (¬ ∃ x y z : ℕ, (n : ℤ) =
      (4*(z : ℤ) - x - 2*y)^2 + (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2) →
    ∃ w x y z : ℤ, w^2 + x^2 + y^2 + z^2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      ∃ m : ℕ, w + x + 2*y - 4*z = 2 * (m : ℤ)^3

private theorem scale {s : ℕ}
    (h : ∃ w x y z : ℤ, w^2 + x^2 + y^2 + z^2 = (s : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      ∃ m : ℕ, w + x + 2*y - 4*z = 2 * (m : ℤ)^3) (t : ℕ) :
    ∃ w x y z : ℤ, w^2 + x^2 + y^2 + z^2 = ((s*t^6 : ℕ) : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2 * (m : ℤ)^3 := by
  obtain ⟨w, x, y, z, hs, hx, hy, hz, m, hm⟩ := h
  have ht : 0 ≤ (t : ℤ)^3 := by positivity
  refine ⟨w*(t : ℤ)^3, x*(t : ℤ)^3, y*(t : ℤ)^3, z*(t : ℤ)^3, ?_,
    mul_nonneg hx ht, mul_nonneg hy ht, mul_nonneg hz ht, m*t, ?_⟩
  · push_cast
    calc
      _ = (w^2 + x^2 + y^2 + z^2)*(t : ℤ)^6 := by ring
      _ = _ := by rw [hs]
  · push_cast
    calc
      _ = (w+x+2*y-4*z)*(t : ℤ)^3 := by ring
      _ = _ := by rw [hm]; ring

private theorem of_zero_cube {n : ℕ}
    (h : ∃ x y z : ℕ, (n : ℤ) =
      (4*(z : ℤ) - x - 2*y)^2 + (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2) :
    ∃ w x y z : ℤ, w^2 + x^2 + y^2 + z^2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      ∃ m : ℕ, w + x + 2*y - 4*z = 2 * (m : ℤ)^3 := by
  obtain ⟨x, y, z, h⟩ := h
  refine ⟨4*(z : ℤ) - x - 2*y, (x : ℤ), (y : ℤ), (z : ℤ), h.symm,
    Int.natCast_nonneg x, Int.natCast_nonneg y, Int.natCast_nonneg z, 0, ?_⟩
  push_cast
  ring

theorem main : H1 → H2 → OMA.R_oeis_a273568_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases hn' : n ≤ 5000
  · exact h₁ n hn hn'
  by_cases hs : ∃ s t : ℕ, 450 < s ∧ s ≤ 5000 ∧ 1 ≤ t ∧ n = s*t^6
  · obtain ⟨s, t, hs₀, hs₁, _, rfl⟩ := hs
    exact scale (h₁ s hs₀ hs₁) t
  by_cases hz : ∃ x y z : ℕ, (n : ℤ) =
      (4*(z : ℤ) - x - 2*y)^2 + (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2
  · exact of_zero_cube hz
  · exact h₂ n (by omega) hs hz

end OMA.R_oeis_a273568_R1_H2_R1_H2_R1

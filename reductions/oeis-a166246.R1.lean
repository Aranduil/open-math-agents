import OMAStatements.S_oeis_a166246

-- Reduction oeis-a166246.R1 of A166246: Primes representable as the sum of two rational cubes.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a166246_R1

/-- Residue class `p ≡ 4 (mod 9)` via the rational elliptic curve `Y² = X³ - 432 p²`:
every prime `p > 31` with `p ≡ 4 (mod 9)` admits a non-torsion rational point (`Y ≠ 0`, `X ≠ 0`)
on `E_p : Y² = X³ - 432 p²` (equivalently `p = x³ + y³` via the standard birational map
`x = (36 p + Y) / (6 X)`, `y = (36 p - Y) / (6 X)`). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 9 = 4 → 31 < p →
    ∃ X Y : ℚ, X ≠ 0 ∧ Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2

/-- Residue class `p ≡ 7 (mod 9)` via `E_p : Y² = X³ - 432 p²`:
every prime `p > 97` with `p ≡ 7 (mod 9)` admits a rational point with `X ≠ 0` on
`Y² = X³ - 432 p²`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 9 = 7 → 97 < p →
    ∃ X Y : ℚ, X ≠ 0 ∧ Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2

/-- Residue class `p ≡ 8 (mod 9)` via `E_p : Y² = X³ - 432 p²`:
every prime `p > 17` with `p ≡ 8 (mod 9)` admits a rational point with `X ≠ 0` on
`Y² = X³ - 432 p²`. -/
def H3 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 9 = 8 → 17 < p →
    ∃ X Y : ℚ, X ≠ 0 ∧ Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2

private lemma sum_cubes_of_weierstrass {p : ℕ} {X Y : ℚ}
    (hX : X ≠ 0) (hE : Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2) :
    ∃ x y : ℚ, x ^ 3 + y ^ 3 = (p : ℚ) := by
  refine ⟨(36 * (p : ℚ) + Y) / (6 * X), (36 * (p : ℚ) - Y) / (6 * X), ?_⟩
  have h6X : (6 * X) ≠ 0 := mul_ne_zero (by norm_num) hX
  field_simp [h6X]
  linear_combination 216 * (p : ℚ) * hE

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a166246.main := by
  intro h1 h2 h3 p hp hmod
  rcases hmod with h4 | h7 | h8
  · by_cases hle : p ≤ 31
    · have hcases : p = 13 ∨ p = 31 := by
        have hge2 : 2 ≤ p := hp.two_le
        interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | omega | (exfalso; norm_num at hp)
      rcases hcases with rfl | rfl
      · exact ⟨2 / 3, 7 / 3, by norm_num⟩
      · exact ⟨137 / 42, -65 / 42, by norm_num⟩
    · obtain ⟨X, Y, hX, hE⟩ := h1 p hp h4 (by omega)
      exact sum_cubes_of_weierstrass hX hE
  · by_cases hle : p ≤ 97
    · have hcases : p = 7 ∨ p = 43 ∨ p = 61 ∨ p = 79 ∨ p = 97 := by
        have hge2 : 2 ≤ p := hp.two_le
        interval_cases p <;>
          first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | omega
          | (exfalso; norm_num at hp)
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, -1, by norm_num⟩
      · exact ⟨1 / 2, 7 / 2, by norm_num⟩
      · exact ⟨5, -4, by norm_num⟩
      · exact ⟨13 / 3, -4 / 3, by norm_num⟩
      · exact ⟨14 / 3, -5 / 3, by norm_num⟩
    · obtain ⟨X, Y, hX, hE⟩ := h2 p hp h7 (by omega)
      exact sum_cubes_of_weierstrass hX hE
  · by_cases hle : p ≤ 17
    · have hp17 : p = 17 := by
        have hge2 : 2 ≤ p := hp.two_le
        interval_cases p <;> first | rfl | omega | (exfalso; norm_num at hp)
      subst hp17
      exact ⟨18 / 7, -1 / 7, by norm_num⟩
    · obtain ⟨X, Y, hX, hE⟩ := h3 p hp h8 (by omega)
      exact sum_cubes_of_weierstrass hX hE
end OMA.R_oeis_a166246_R1

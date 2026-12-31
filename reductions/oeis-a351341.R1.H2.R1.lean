import OMAReductions.R_oeis_a351341_R1

-- Reduction oeis-a351341.R1.H2.R1 of the step oeis-a351341.R1.H2 (conjecture 2 of Sun for k = 5, 6, 7).
-- Credit: @PaulClark4AWC
--
-- What is proved here, with no gaps: the case k = 5, for every integer n (negative n included),
-- by one polynomial identity, valid for every integer t:
--   (t^2 + t + 2)^5 + (t^2 + t + 3)^5
--     - (t^5 + 4 t^4 + 11 t^3 + 18 t^2 + 19 t + 8)^2
--     - (t^5 + t^4 + 3 t^3 - 5 t^2 - 6 t - 15)^2 = t - 14.
-- Take t = n + 14. Both bases t^2 + t + 2 and t^2 + t + 3 are positive for every integer t.
-- What is left: H1 (the case k = 6) and H2 (the case k = 7).

namespace OMA.R_oeis_a351341_R1_H2_R1

/-- Conjecture 2 of the entry for k = 6. -/
def H1 : Prop :=
  ∀ n : ℤ, ∃ x y z w : ℕ,
    n = (x : ℤ) ^ 6 + (y : ℤ) ^ 6 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2)

/-- Conjecture 2 of the entry for k = 7. -/
def H2 : Prop :=
  ∀ n : ℤ, ∃ x y z w : ℕ,
    n = (x : ℤ) ^ 7 + (y : ℤ) ^ 7 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2)

/-- The identity
(t^2+t+2)^5 + (t^2+t+3)^5 - (t^5+4t^4+11t^3+18t^2+19t+8)^2 - (t^5+t^4+3t^3-5t^2-6t-15)^2 = t - 14. -/
theorem key_five (t : ℤ) : ∃ x y z w : ℕ,
    t - 14 = (x : ℤ) ^ 5 + (y : ℤ) ^ 5 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  have hx : 0 ≤ t ^ 2 + t + 2 := by nlinarith [sq_nonneg (2 * t + 1)]
  have hy : 0 ≤ t ^ 2 + t + 3 := by nlinarith [sq_nonneg (2 * t + 1)]
  refine ⟨(t ^ 2 + t + 2).toNat, (t ^ 2 + t + 3).toNat,
    (t ^ 5 + 4 * t ^ 4 + 11 * t ^ 3 + 18 * t ^ 2 + 19 * t + 8).natAbs,
    (t ^ 5 + t ^ 4 + 3 * t ^ 3 - 5 * t ^ 2 - 6 * t - 15).natAbs, ?_⟩
  rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  simp only [Int.natCast_natAbs, sq_abs]
  ring

/-- Conjecture 2 for k = 5 and every integer n. -/
theorem five_case (n : ℤ) : ∃ x y z w : ℕ,
    n = (x : ℤ) ^ 5 + (y : ℤ) ^ 5 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  obtain ⟨x, y, z, w, h⟩ := key_five (n + 14)
  exact ⟨x, y, z, w, by rw [← h]; ring⟩

theorem main : H1 → H2 → OMA.R_oeis_a351341_R1.H2 := by
  intro h6 h7 k hk n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact five_case n
  · exact h6 n
  · exact h7 n

end OMA.R_oeis_a351341_R1_H2_R1

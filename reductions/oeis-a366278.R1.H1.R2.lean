import OMAReductions.R_oeis_a366278_R1

-- Reduction oeis-a366278.R1.H1.R2
-- Credit: @TheBeems
-- The gap criterion in H1 is motivated by the complement in R1 by @kumagi
-- and the binary gap observation credited there to @perturbedmuffin and others.
-- The new obstruction is a forced 101 at bit 2*j just below odd multiples
-- of 2^j. It uses the borrow from the cubic and quartic terms.
namespace OMA.R_oeis_a366278_R1_H1_R2
open OMA.S_oeis_a366278

def H1 : Prop :=
  ∀ (f : ℕ → ℕ), HasPermutationRule f → ∀ m : ℕ, 1 < m → Odd m →
    4 ∣ powerExponent m → 4 ∣ powerExponent (f (reverseOddPart m)) →
    ∃ x : ℕ, 1 < x ∧ Odd x ∧ m = x ^ 4 ∧
      ∀ j : ℕ, 3 ≤ j → m / (2 ^ j) ^ 2 % 8 ≠ 5

def H2 : Prop :=
  ∀ (f : ℕ → ℕ), HasPermutationRule f → ∀ x : ℕ, 1 < x → Odd x →
    (∀ j r a : ℕ, 3 ≤ j → Odd r → Odd a → x + a = r * 2 ^ j →
      3 * a ≤ x → (2 ^ j) ^ 2 < a ^ 3 * (4 * x + 3 * a)) →
    ¬ 4 ∣ powerExponent (f (reverseOddPart (x ^ 4)))

theorem main : H1 → H2 → OMA.R_oeis_a366278_R1.H1 := by
  intro gap outside f hf m hm ho he bad
  obtain ⟨x, hx, ox, rfl, avoid⟩ := gap f hf m hm ho he bad
  refine outside f hf x hx ox ?_ bad
  intro j r a hj hr ha eq small
  by_contra! le
  apply avoid j hj
  let B : ℕ := 2 ^ j
  have pos : 0 < B := by unfold B; positivity
  obtain ⟨t, ht⟩ : 8 ∣ B := by
    exact pow_dvd_pow 2 hj
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le small
  obtain ⟨w, hw⟩ := hr.mul ha
  let C := r ^ 3 * t * c + 3 * w * (w + 1)
  have key : x ^ 4 + a ^ 3 * (4 * x + 3 * a) = B ^ 2 * (8 * C + 6) := by
    calc
      _ = (x + a) ^ 3 * c + 6 * (x + a) ^ 2 * a ^ 2 := by rw [hc]; ring
      _ = (r * B) ^ 3 * c + 6 * B ^ 2 * (r * a) ^ 2 := by
        change x + a = r * B at eq
        rw [eq]
        ring
      _ = _ := by rw [hw, ht]; unfold C; ring
  have ap : 0 < a := by
    obtain ⟨z, hz⟩ := ha
    omega
  have dp : 0 < a ^ 3 * (4 * x + 3 * a) := by positivity
  change a ^ 3 * (4 * x + 3 * a) ≤ B ^ 2 at le
  have hp : 0 < B ^ 2 := by positivity
  have lo : 8 * C + 5 ≤ x ^ 4 / B ^ 2 := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    have ident : B ^ 2 * (8 * C + 6) = (8 * C + 5) * B ^ 2 + B ^ 2 := by ring
    omega
  have hi : x ^ 4 / B ^ 2 < 8 * C + 6 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm (8 * C + 6), ← key]
    omega
  change x ^ 4 / B ^ 2 % 8 = 5
  omega

end OMA.R_oeis_a366278_R1_H1_R2

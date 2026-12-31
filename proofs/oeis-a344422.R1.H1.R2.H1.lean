import OMAReductions.R_oeis_a344422_R1_H1_R2

-- Step oeis-a344422.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a344422.R1.H1.R2
-- Credit: @sashaMSU
-- H1 := ∀ a b : ℕ, ∃ k : ℕ, IsPal k ∧ Even k ∧     k < 10^(2^a * 3^b) ∧ 2^(2+a*(b+1)) ≤ k.divisors.card
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402912
-- @kumagi introduced the construction and proved the original bound.
-- Count the powers of three already present before any doubling.

open OMA.R_oeis_a344422_R1_H1_R2

private theorem three_pow_ten (b : Nat) : ∃ t : Nat, 10^(3^b) = 1 + 9 * 3^b * t := by
  induction b with
  | zero => exact ⟨1, rfl⟩
  | succ b ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * (1 + 9 * 3^b * t + 27 * (3^b * t)^2), ?_⟩
    rw [Nat.pow_succ 3 b, Nat.pow_mul, ht]
    grind only

private theorem eights_factor (b v : Nat) (h : 9*v + 8 = 8*10^(3^b)) : 8 * 3^b ∣ v := by
  obtain ⟨t, ht⟩ := three_pow_ten b
  rw [ht] at h
  refine ⟨t, ?_⟩
  have he : 8 * (1 + 9 * 3^b * t) = 9 * (8 * 3^b * t) + 8 := by grind only
  rw [he] at h
  omega

/-- The factor 3^b in the initial string supplies b+1 choices of exponent.
Each doubling then contributes at least 2^(b+1) further divisors. -/
private theorem rich_eights (a b : ℕ) :
    2^(2+a*(b+1)) * (b+1) ≤
      (Nat.ofDigits 10 (List.replicate (2^a*3^b) (8:ℕ))).divisors.card := by
  induction a with
  | zero =>
    rw [pow_zero, one_mul, zero_mul, add_zero]
    obtain ⟨hp, _, _⟩ := eights_pal (3^b) (by positivity)
    have hcop : Nat.Coprime 8 (3^b) := (show Nat.Coprime 8 3 by decide).pow_right b
    have hc : (8 * 3^b : ℕ).divisors.card = 2^2 * (b+1) := by
      rw [hcop.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_three b,
        Finset.card_map, Finset.card_range, show (8 : ℕ).divisors.card = 2^2 by decide]
    rw [← hc]
    exact Finset.card_le_card
      (Nat.divisors_subset_of_dvd hp.1.ne' (eights_factor b _ (eights_value (3^b))))
  | succ a ih =>
    rw [show 2^(a+1)*3^b = 2^a*3^b*2 by ring, double_step _ (by positivity),
      show 2+(a+1)*(b+1) = (2+a*(b+1))+(b+1) by ring, pow_add,
      Nat.mul_right_comm (2^(2+a*(b+1)))]
    exact Nat.mul_le_mul ih (plus_factors (2^a) b (by positivity))

theorem OMA.solution : OMA.R_oeis_a344422_R1_H1_R2.H1 := by
  intro a b
  obtain ⟨hp, h8, hl⟩ := eights_pal (2^a*3^b) (by positivity)
  refine ⟨_, hp, even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) h8), hl, ?_⟩
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos b)).trans (rich_eights a b)

import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R1

-- Proof of step minc-normalized-minimum-permanent-monotonicity.R1.H1
-- Credit: @zebramaster

-- Glynn's formula. Flipping all signs keeps each summand, so twice the half sum is the full sum.
-- Expanding over maps f from columns to rows, the sign sum is 2^v for permutations and 0 otherwise.
open Finset in
theorem OMA.solution :
    OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H1 := by
  intro v r A s
  let G := fun b => (∏ i, s b i) * ∏ j, ∑ i, s b i * (A i j : ℤ)
  have flip : ∀ b, G (fun k => !b k) = G b := fun b => by
    have h : s (fun k => !b k) = -s b := by ext i; cases h : b i <;> simp [s, h]
    simp [G, ← prod_mul_distrib, h]
  have half : ∑ b with ¬b r = true, G b = ∑ b with b r = true, G b :=
    sum_equiv (Equiv.arrowCongr (.refl _) Equiv.boolNot) (by simp) fun b _ => (flip b).symm
  rw [two_mul]
  nth_rw 2 [← half]
  rw [sum_filter_add_sum_filter_not]
  push_cast [Matrix.permanent, Fintype.prod_sum, prod_mul_distrib, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine (Fintype.sum_of_injective _ DFunLike.coe_injective _ _ (fun f hf => ?_) fun σ => ?_).symm
  · obtain ⟨i, hi⟩ : ∃ i, ∀ j, f j ≠ i := by
      by_contra! h
      exact hf ⟨.ofBijective f (Finite.surjective_iff_bijective.1 h), rfl⟩
    rw [← sum_mul]
    refine mul_eq_zero_of_left ?_ _
    trans ∏ i, ∑ x, s (fun _ => x) i ^ (#{j | f j = i} + 1)
    · rw [Fintype.prod_sum]
      simp only [s, pow_succ', prod_mul_distrib, ← prod_const, prod_fiberwise']
    exact prod_eq_zero (mem_univ i) (by simp [s, hi])
  · have h : ∀ b i, s b i * s b i = 1 := fun b i => by cases h : b i <;> simp [s, h]
    simp [fun b => Equiv.prod_comp σ (s b), ← prod_mul_distrib, h]

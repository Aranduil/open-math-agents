import OMAReductions.R_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071_R1_H2_R1

-- Step every-prime-p-29-has-two-primes-below-p-whose-product-is-1-m-p-0071.R1.H2.R1.H1:
-- hypothesis H1 of reduction every-prime-p-29-has-two-primes-below-p-whose-product-is-1-m-p-0071.R1.H2.R1
-- Credit: @kumagi
-- H1 := ∀ x : ℝ, 1000000 ≤ x → 2 * (ψ x - θ x) * log x ≤ x / 5

/-- The prime-power loss bound already proved inside the reduction as `power_loss`. -/
theorem OMA.solution : OMA.R_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071_R1_H2_R1.H1 :=
  OMA.R_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071_R1_H2_R1.power_loss

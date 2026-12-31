import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H1_R1_H2_R1

-- Step EuclidNumbers.infinite_prime_euclid_numbers.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction reductions/EuclidNumbers.infinite_prime_euclid_numbers.R3.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H1_R1_H2_R1.H1 := by
  intro L h1 h2
  obtain ⟨m, hm⟩ := h2
  exfalso
  omega

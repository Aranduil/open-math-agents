import OMAReductions.R_oeis_a064114_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a064114.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064114.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → 2 ∣ n → ¬ 4 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n →     IsUnitaryAbundant n → (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →     5 ≤ n.primeFactors.card → IsUnitaryPseudoperfect n

theorem OMA.solution : OMA.R_oeis_a064114_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  -- Source: https://lefttosolve.com/r/192808#proofs/oeis-a338790.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean
  intro n hlo hhi heven hfour _ _ _ _ hcard
  have few : ∀ i : Fin 150, (602 + 4 * i.val).primeFactors.card < 5 := by
    decide +kernel
  let i : Fin 150 := ⟨n / 4 - 150, by omega⟩
  have hi : 602 + 4 * i.val = n := by
    dsimp [i]
    omega
  have h := few i
  rw [hi] at h
  exact False.elim ((Nat.not_lt_of_ge hcard) h)

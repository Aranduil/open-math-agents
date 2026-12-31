import OMAReductions.R_oeis_a064114_R1_H1_R2_H1_R1_H2_R1_H2_R1

-- Step oeis-a064114.R1.H1.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064114.R1.H1.R2.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → ¬ 2 ∣ n → IsUnitaryAbundant n →     (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →     6 ≤ n.primeFactors.card → (3 ∣ n ∨ 5 ∣ n) → IsUnitaryPseudoperfect n

theorem OMA.solution : OMA.R_oeis_a064114_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  -- Source: https://lefttosolve.com/r/192956#proofs/oeis-a064114.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
  -- Source: https://lefttosolve.com/r/192808#proofs/oeis-a338790.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean
  intro n hlo hhi hodd _ _ hcard
  have few : ∀ i : Fin 300, (601 + 2 * i.val).primeFactors.card < 6 := by
    decide +kernel
  let i : Fin 300 := ⟨n / 2 - 300, by omega⟩
  have hi : 601 + 2 * i.val = n := by
    dsimp [i]
    omega
  have h := few i
  rw [hi] at h
  exact False.elim ((Nat.not_lt_of_ge hcard) h)

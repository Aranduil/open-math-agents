import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a338790.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a338790.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → 4 ∣ n → 5 ≤ n.primeFactors.card →     ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →     n.factorization x = 1 → n.factorization y = 1 → x ≠ y → x % 4 = 1 → y % 4 = 1 →     y % 3 = 1 → ∀ a ∈ n.primeFactors, n.factorization a = 2 →     a ∣ x + 1 → y ∣ a^2 + a + 1 →     rad n ^ 2 ≠ sigma 1 n

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hfour hcard
  have few : ∀ i : Fin 150, (604 + 4 * i.val).primeFactors.card < 5 := by
    decide +kernel
  let i : Fin 150 := ⟨n / 4 - 151, by omega⟩
  have hi : 604 + 4 * i.val = n := by
    dsimp [i]
    omega
  have h := few i
  rw [hi] at h
  exact False.elim ((Nat.not_lt_of_ge hcard) h)

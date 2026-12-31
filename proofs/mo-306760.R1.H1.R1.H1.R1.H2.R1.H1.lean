import OMAReductions.R_mo_306760_R1_H1_R1_H1_R1_H2_R1

-- Step mo-306760.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction mo-306760.R1.H1.R1.H1.R1.H2.R1
-- Credit: @jaltez
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 325 → Odd n → IsSquare n → 3 ∈ n.primeFactors → 5 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

theorem OMA.solution : OMA.R_mo_306760_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hsq _ _
  rcases hsq with ⟨k, hk⟩
  have h1 : k ≤ 18 := by
    by_contra h
    have : 19 ≤ k := by omega
    have : 19 * 19 ≤ k * k := Nat.mul_le_mul this this
    omega
  have h2 : 18 ≤ k := by
    by_contra h
    have : k ≤ 17 := by omega
    have : k * k ≤ 17 * 17 := Nat.mul_le_mul this this
    omega
  have hk18 : k = 18 := by omega
  subst hk18
  rcases hodd with ⟨m, hm⟩
  omega

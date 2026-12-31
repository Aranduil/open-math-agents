import OMAReductions.R_mse_2615963_R2_H2_R1_H2_R1

/-!
Each prime receives the baseline weight 1/23, plus its exact excess when
smaller. Even counting every excess, eight weights sum to at most
111429982 / 111546435. For fewer primes the margin is larger.
Source: https://github.com/seanm27lol/left-to-solve-research/blob/0777dbe2a910c5564e13c2278bae6547f2ace5be/notes/17-chebyshev.md
The finite-weight method was also used by @e-zl in #134657.
-/

open Finset

theorem OMA.solution : OMA.R_mse_2615963_R2_H2_R1_H2_R1.H1 := by
  intro n ho sq h4 h8
  let w := fun p : ℕ => if p < 23 ∧ p.Prime ∧ 3 ≤ p then 111546435 / p - 4849845 else 0
  have total : ∑ p ∈ range 23, w p = 72631222 := by
    dsimp [w]
    decide +kernel
  have weight : ∑ p ∈ n.primeFactors, w p ≤ 72631222 := by
    rw [← total]
    calc
      _ = ∑ p ∈ n.primeFactors ∩ range 23, w p := by
        symm
        apply sum_subset inter_subset_left
        intro p hp hx
        have h : ¬ p < 23 := fun h => hx (mem_inter.mpr ⟨hp,mem_range.mpr h⟩)
        simp [w,h]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; omega)
  have lower (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    omega
  have prod := Finset.prod_le_prod' lower
  simp only [prod_const, Nat.prod_primeFactors_of_squarefree sq] at prod
  have point (p : ℕ) (hp : p ∈ n.primeFactors) :
      111546435 * (n / p) ≤ (4849845 + w p) * n := by
    have h : 111546435 ≤ (4849845 + w p) * p := by
      by_cases hlt : p < 23
      · have tab : ∀ i ∈ range 23, Nat.Prime i → 3 ≤ i → 111546435 ≤ (4849845 + w i) * i := by
          dsimp [w]
          decide +kernel
        exact tab p (mem_range.mpr hlt) (Nat.prime_of_mem_primeFactors hp) (lower p hp)
      · simp [w,hlt]
        omega
    calc
      _ ≤ (4849845 + w p) * p * (n / p) := Nat.mul_le_mul_right _ h
      _ = _ := by rw [mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
  have h := Finset.sum_le_sum point
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, sum_const, smul_eq_mul] at h
  by_cases h7 : n.primeFactors.card ≤ 7
  · have le : 81 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 3) h4).trans prod
    have cap : n.primeFactors.card * 4849845 + ∑ p ∈ n.primeFactors, w p ≤ 106580137 := by omega
    have := h.trans (Nat.mul_le_mul_right n cap)
    omega
  · have le : 6561 ≤ n :=
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 8 ≤ n.primeFactors.card)).trans prod
    have cap : n.primeFactors.card * 4849845 + ∑ p ∈ n.primeFactors, w p ≤ 111429982 := by omega
    have := h.trans (Nat.mul_le_mul_right n cap)
    omega

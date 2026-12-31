import OMAReductions.R_oeis_a201560_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_oeis_a201560_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ h2 _ _ hm
  exfalso
  have h6 : 6 ≤ n.primeFactors.card := by
    have hodd : ∀ p ∈ n.primeFactors, p % 2 = 1 := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
      rcases hpr.eq_two_or_odd with h | h <;> omega
    have hres := hm 2 hodd
    omega
  set S := n.primeFactors
  have hprod : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  let A := S.filter (fun p => p ≤ 7)
  let B := S.filter (fun p => ¬ p ≤ 7)
  have hAB_card : A.card + B.card = S.card := by
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  have hAB_prod : (∏ p ∈ A, p) * (∏ p ∈ B, p) = ∏ p ∈ S, p :=
    Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ 7) id
  have hA_sub : A ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hle := (Finset.mem_filter.mp hp).2
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h2 : 2 ≤ p := hpr.two_le
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hpr (by decide)
    · simp
    · exact absurd hpr (by decide)
    · simp
  have hA_le4 : A.card ≤ 4 := le_trans (Finset.card_le_card hA_sub) (by decide)
  have hB_ge11 : ∀ p ∈ B, 11 ≤ p := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hgt := (Finset.mem_filter.mp hp).2
    have hpr := Nat.prime_of_mem_primeFactors hmem
    by_contra hlt
    have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases hcases with rfl | rfl | rfl <;> exact absurd hpr (by decide)
  have hB_pow : 11 ^ B.card ≤ ∏ p ∈ B, p := by
    calc 11 ^ B.card = ∏ _p ∈ B, 11 := by simp
      _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod' (fun p hp => hB_ge11 p hp)
  have hA_pow : 2 ^ A.card ≤ ∏ p ∈ A, p := by
    calc 2 ^ A.card = ∏ _p ∈ A, 2 := by simp
      _ ≤ ∏ p ∈ A, p := Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le)
  have h5 : 5 ≤ S.card := by omega
  have hB_ge1 : 1 ≤ B.card := by omega
  by_cases hB1 : B.card = 1
  · have hA4 : A.card = 4 := by omega
    have hA_eq : A = ({2, 3, 5, 7} : Finset ℕ) := Finset.eq_of_subset_of_card_le hA_sub (by rw [hA4]; decide)
    have hA_prod : ∏ p ∈ A, p = 210 := by rw [hA_eq]; decide
    have hB11 : 11 ≤ ∏ p ∈ B, p := by simpa [hB1] using hB_pow
    have hge : 210 * 11 ≤ ∏ p ∈ S, p := by rw [← hAB_prod, hA_prod]; exact Nat.mul_le_mul_left 210 hB11
    omega
  · by_cases hB2 : B.card = 2
    · have hA3 : 3 ≤ A.card := by omega
      have h23 : 8 ≤ ∏ p ∈ A, p := le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) hA3) hA_pow
      have h121 : 121 ≤ ∏ p ∈ B, p := by simpa [hB2] using hB_pow
      have hge : 8 * 121 ≤ ∏ p ∈ S, p := by rw [← hAB_prod]; exact Nat.mul_le_mul h23 h121
      omega
    · have hB3 : 3 ≤ B.card := by omega
      have h1331 : 1331 ≤ ∏ p ∈ B, p := le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 11) hB3) hB_pow
      have hA1 : 1 ≤ ∏ p ∈ A, p := le_trans (Nat.one_le_pow A.card 2 (by omega)) hA_pow
      have hge : 1 * 1331 ≤ ∏ p ∈ S, p := by rw [← hAB_prod]; exact Nat.mul_le_mul hA1 h1331
      omega

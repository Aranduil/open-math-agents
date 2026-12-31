import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H1_R1_H2_R1

-- Step DescartesNumber.descartes_number_unique.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction DescartesNumber.descartes_number_unique.R1.H2.R1.H1.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ m w : ℕ, 300 < m → m ≤ 600 → IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →     3 ∣ m → 5 ∣ m → 25 ≤ w → 3 ≤ m.primeFactors.card →     sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →     False

theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m w h1 h2 _ hsq _ h3 h5 _ _ _ _
  obtain ⟨r, rfl⟩ := hsq
  have r3 : 3 ∣ r := ((Nat.Prime.dvd_mul Nat.prime_three).mp h3).elim id id
  have r5 : 5 ∣ r := ((Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h5).elim id id
  obtain ⟨s, rfl⟩ : 15 ∣ r := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) r3 r5
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s <;> omega
  · nlinarith


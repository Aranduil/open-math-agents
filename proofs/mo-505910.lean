import OMAStatements.S_mo_505910

-- Problem: Jacobian ideal of an ideal (MathOverflow 505910)
-- Upstream: statements/mo-505910.lean (declaration OMA.S_mo_505910.main)
-- Compute the minors; -2y^3 is not a multiple of x, by its coefficient of y^3.

namespace OMA.P505910

open OMA.S_mo_505910

theorem d0x : MvPowerSeries.pderiv ℂ 0 x = 1 := by simp [x]
theorem d1x : MvPowerSeries.pderiv ℂ 1 x = 0 := by simp [x]
theorem d0y : MvPowerSeries.pderiv ℂ 0 y = 0 := by simp [y]
theorem d1y : MvPowerSeries.pderiv ℂ 1 y = 1 := by simp [y]

theorem m12 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  simp only [minor, Derivation.leibniz_pow, d0x, d1x, d0y, d1y]
  simp
  ring

theorem m13 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  simp only [minor, Derivation.leibniz_pow, Derivation.leibniz, d0x, d1x, d0y, d1y]
  simp
  ring

theorem m23 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  simp only [minor, Derivation.leibniz_pow, Derivation.leibniz, d0x, d1x, d0y, d1y]
  simp
  ring

theorem jac2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
  unfold Jac
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    simpa using m12
  · rintro rfl
    exact ⟨0, 1, by decide, by simpa using m12.symm⟩

theorem jac3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] =
    Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  unfold Jac
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · left; simpa using m12
    · right; left; simpa using m13
    · right; right; simpa using m23
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, by simpa using m12.symm⟩
    · exact ⟨0, 2, by decide, by simpa using m13.symm⟩
    · exact ⟨1, 2, by decide, by simpa using m23.symm⟩

theorem not_mem : (-2 * y ^ 3 : R) ∉ Ideal.span {4 * x * y} := by
  intro h
  rw [Ideal.mem_span_singleton] at h
  have hx : (MvPowerSeries.X 0 : R) ∣ -2 * y ^ 3 :=
    dvd_trans ⟨4 * y, by simp only [x]; ring⟩ h
  rw [MvPowerSeries.X_dvd_iff] at hx
  have := hx (Finsupp.single 1 3) (by simp)
  have e : (-2 * y ^ 3 : R) = MvPowerSeries.C (-2 : ℂ) * MvPowerSeries.X 1 ^ 3 := by
    simp [y, map_ofNat]
  rw [e, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow] at this
  simp at this

end OMA.P505910

open OMA.P505910 OMA.S_mo_505910 in
theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  refine ⟨?_, jac2, jac3, ?_⟩
  · apply le_antisymm
    · exact Ideal.span_mono (by intro p hp; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp ⊢; tauto)
    · rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [jac2, jac3]
    refine lt_of_le_of_ne (Ideal.span_mono (by simp)) ?_
    intro h
    apply not_mem
    rw [h]
    exact Ideal.subset_span (by simp)

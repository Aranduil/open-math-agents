import OMAStatements.S_mo_364760
import Mathlib
-- Credit: @pankajarm

section
open OMA.S_mo_364760 Polynomial

abbrev P (A : Type) [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A] (b : ℕ) : CohomologyPair :=
  ⟨A, Fin b → ℚ, ‹_›, ‹_›, ‹_›, inferInstance, inferInstance, inferInstance⟩

theorem OMA.solution : type_of% @OMA.S_mo_364760.main := by
  refine ⟨?_, ?_, ?_⟩
  · and_intros
    any_goals (simp [InFlatFamily, famT, famX, famY, famZ, specFiberProj, specFiberNilp, specialFiberMul, coeff_one, coeff_X_pow]; done)
    any_goals (simp only [famT, famX, famY, famZ]; ring1)
    · intro p q hp hq
      simp_all [InFlatFamily, mul_coeff_one]
    · intro p q hp hq
      refine ⟨(coeff_map _ _).trans hp, by simp_all [InFlatFamily, specFiberProj, specFiberNilp, specialFiberMul, mul_coeff_one],
        fun ⟨h1, h2⟩ => ?_, ?_⟩
      · obtain ⟨r, rfl⟩ : famT ∣ p := (C_dvd_iff_dvd_coeff _ _).2 fun i => X_dvd_iff.2 <| by
          simpa [specFiberProj] using congr(coeff $h1 i)
        exact ⟨r, by simpa [specFiberNilp, InFlatFamily, famT] using h2, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        simp_all [InFlatFamily, specFiberProj, specFiberNilp, famT]
    · intro q c (hq : q.coeff 1 = 0)
      refine ⟨q.map C + C (C c * X) * X, by simp [InFlatFamily, hq], by ext; simp [specFiberProj], by simp [specFiberNilp]⟩
    · intro t0 ht
      refine ⟨fun q => ⟨q.map C + C (C (q.coeff 1 / t0) * (X - C t0)) * X, by simp [InFlatFamily, ht],
        by ext; simp [evalAt]⟩, fun p hp => ?_⟩
      rw [famT, ← C_sub]
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨r, rfl⟩ : C (X - C t0) ∣ p := (C_dvd_iff_dvd_coeff _ _).2 fun i => dvd_iff_isRoot.2 <| by
          simpa [evalAt] using congr(coeff $h i)
        exact ⟨r, by simpa [InFlatFamily, sub_mul, ht] using hp, rfl⟩
      · rintro ⟨r, -, rfl⟩
        simp [evalAt]
  · intro HK HX0 HC HXt hL hK ⟨h0c, hcp, hcn⟩ ⟨htp, htn⟩
    have hD : ∀ m, h0 (HX0 m) = h0 (HC m) + 1 ∧ h1 (HX0 m) = h1 (HC m) := fun m => by
      obtain ⟨L⟩ := hL m
      obtain ⟨hK0, hK1⟩ := hK m
      unfold h0 h1 at *
      have := Module.finrank_zero_iff.mp hK1
      have r0 := L.p0.finrank_range_add_finrank_ker
      have r1 := L.p1.finrank_range_add_finrank_ker
      rw [L.exact_at_HC0, Subsingleton.elim L.delta 0, LinearMap.ker_zero, finrank_top, ← L.exact_at_HX0,
        LinearMap.finrank_range_of_inj L.i0_injective] at r0
      rw [LinearMap.range_eq_top.2 L.p1_surjective, finrank_top, ← L.exact_at_HX1] at r1
      have := L.i1.finrank_range_le
      omega
    have H := fun m : ℤ => (⟨hD m, hcp m, hcn m, htp m, htn m,
      (· ▸ h0c : m = 0 → h0 (HC m) = 1 ∧ h1 (HC m) = 1)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    have := H 0
    refine ⟨hD, by omega, by omega, by omega, by omega, by omega, by omega, fun m => ?_, fun m _ => ?_, fun m _ => ?_⟩
    all_goals
      have := H m
      try unfold chi
      omega
  · let a : ℤ → ℕ := fun k => if k = 0 then 1 else k.toNat
    refine ⟨fun _ => P ℚ 0, fun m => P (ℚ × (Fin (a (3 * m)) → ℚ)) (a (-3 * m)),
      fun m => P (Fin (a (3 * m)) → ℚ) (a (-3 * m)),
      fun m => P (Fin (3 * m + 1).toNat → ℚ) (-3 * m - 1).toNat,
      fun m => ⟨⟨.inl ℚ _ _, .snd ℚ _ _, 0, 0, .id, LinearMap.inl_injective, ?_, ?_, Subsingleton.elim _ _, ?_, Function.surjective_id⟩⟩,
      fun m => ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, fun m _ => ⟨?_, ?_⟩, fun m _ => ⟨?_, ?_⟩⟩,
      ⟨fun m _ => ⟨?_, ?_⟩, fun m _ => ⟨?_, ?_⟩⟩⟩
    all_goals simp [IsExactAt, h0, h1, a, LinearMap.range_inl]
    all_goals (try split_ifs) <;> omega
end

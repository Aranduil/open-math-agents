import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R3_H1_R1
import Mathlib

-- Step ERH.extended_riemann_hypothesis.R2.H2.R3.H1.R1.H2: hypothesis H2 of reduction
-- ERH.extended_riemann_hypothesis.R2.H2.R3.H1.R1
-- Credit: @joseantoniovegaruiz2
-- Euler-factor transfer from an imprimitive character to its primitive character.

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R3_H1_R1.H2 := by
  classical
  intro q _ χ _ _ s hgt hdisj hχ₀
  have hfac : χ.LFunction s =
      χ.primitiveCharacter.LFunction s *
        ∏ p ∈ q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
    have hχ₀ne : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
      rcases hdisj with hχ | hs
      · left
        intro h
        apply hχ
        calc χ = (DirichletCharacter.changeLevel χ.conductor_dvd_level) χ.primitiveCharacter :=
              (DirichletCharacter.changeLevel_primitiveCharacter χ).symm
          _ = (DirichletCharacter.changeLevel χ.conductor_dvd_level)
                (1 : DirichletCharacter ℂ χ.conductor) := by rw [h]
          _ = 1 := DirichletCharacter.changeLevel_one χ.conductor_dvd_level
      · exact Or.inr hs
    have h := DirichletCharacter.LFunction_changeLevel (M := χ.conductor) (N := q)
      χ.conductor_dvd_level χ.primitiveCharacter (s := s) hχ₀ne
    rw [DirichletCharacter.changeLevel_primitiveCharacter χ] at h
    exact h
  rw [hfac]
  refine mul_ne_zero hχ₀ ?_
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases hdvd : p ∣ χ.conductor
  · have hzero : χ.primitiveCharacter (p : ZMod χ.conductor) = 0 := by
      rw [MulChar.apply_eq_zero_iff]
      intro hunit
      exact ((ZMod.isUnit_prime_iff_not_dvd hpprime).mp hunit) hdvd
    rw [hzero]
    simp
  · have hunit : IsUnit (p : ZMod χ.conductor) :=
      (ZMod.isUnit_prime_iff_not_dvd hpprime).mpr hdvd
    obtain ⟨u, hu⟩ := hunit
    have hnorm_chi : ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ = 1 := by
      have hmem : MulChar.equivToUnitHom χ.primitiveCharacter u ∈
          rootsOfUnity (Fintype.card (ZMod χ.conductor)ˣ) ℂ :=
        MulChar.apply_mem_rootsOfUnity u
      have hnorm := Complex.norm_eq_one_of_mem_rootsOfUnity hmem
      rw [MulChar.coe_equivToUnitHom, hu] at hnorm
      exact hnorm
    have hnorm_p : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hpprime.pos
      simpa [Complex.neg_re] using Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-s)
    have hnorm_prod :
        ‖χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s)‖ =
          (p : ℝ) ^ (-s.re) := by
      rw [Complex.norm_mul, hnorm_chi, hnorm_p, one_mul]
    have hlt : (p : ℝ) ^ (-s.re) < 1 := by
      refine Real.rpow_lt_one_of_one_lt_of_neg ?_ ?_
      · exact_mod_cast hpprime.one_lt
      · linarith
    intro hzero
    have hz1 : χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s) = 1 := by
      have := sub_eq_zero.mp hzero
      exact this.symm
    rw [hz1] at hnorm_prod
    rw [norm_one] at hnorm_prod
    linarith

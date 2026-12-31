import OMAStatements.S_mo_143399_c2
import Mathlib

open OMA.S_mo_143399_c2 Quaternion in
open Matrix hiding IsHermitian in
theorem OMA.solution : type_of% @OMA.S_mo_143399_c2.main :=
  by
  refine ⟨fun K _ h2 a b t α ha hb h => ?_, fun K _ h2 a b ha _ => ?_⟩
  · let B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b := by
      refine ⟨!![0, a; 1, 0], !![α, -(a * t); t, -α], _, ?_, ?_, rfl, ?_⟩ <;> simp [one_fin_two] <;>
        and_intros <;> first | ring1 | linear_combination h
    have val x : B.liftHom x = !![x.re + α * x.imJ + a * t * x.imK, a * x.imI - a * t * x.imJ - a * α * x.imK;
        x.imI + t * x.imJ + α * x.imK, x.re - α * x.imJ - a * t * x.imK] := by
      simp [QuaternionAlgebra.Basis.lift, B, algebraMap_eq_diagonal, ← Matrix.ext_iff, Fin.forall_fin_two] <;> and_intros <;> ring
    have inj : Function.Injective B.liftHom := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      rw [val, ← Matrix.ext_iff] at hx
      simp [Fin.forall_fin_two] at hx
      obtain ⟨⟨e00, e01⟩, e10, e11⟩ := hx
      have h0 : 2 * x.re = 0 := by linear_combination e00 + e11
      have h1 : 2 * a * x.imI = 0 := by linear_combination e01 + a * e10
      have hJ : 2 * b * x.imJ = 0 := by linear_combination α * (e00 - e11) - t * (a * e10 - e01) - 2 * x.imJ * h
      have hK : 2 * a * b * x.imK = 0 := by linear_combination α * (a * e10 - e01) - a * t * (e00 - e11) - 2 * a * x.imK * h
      simp [h2, ha, hb] at h0 h1 hJ hK
      ext <;> assumption
    have bij : Function.Bijective B.liftHom := ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.liftHom.toLinearMap) (by simp [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix])).1 inj⟩
    refine ⟨.ofBijective _ bij, ?_, ?_, fun x => ?_, fun x => ?_⟩ <;>
      simp only [AlgEquiv.coe_ofBijective, val] <;> rw [← Matrix.ext_iff] <;>
      simp [sigma, qi, Matrix.inv_def, det_fin_two, adjugate_fin_two, mul_apply, vecMul, dotProduct,
        Fin.forall_fin_two] <;> and_intros <;> field_simp <;> ring
  · have s3 (c d : ℍ[K,a,b]) : sigma a b c * (qi a b * d) = qi a b * (star c * d) := by
      ext <;> simp [sigma, qi] <;> field_simp <;> ring
    have s5 (d : ℍ[K,a,b]) : sigma a b (qi a b * d) = qi a b * -star d := by
      ext <;> simp [sigma, qi] <;> field_simp
    refine ⟨?_, fun V _ _ f => ?_, ?_⟩
    · rintro ⟨ψ, hψ⟩
      set j : ℍ[K,a,b] := ⟨0, 0, 1, 0⟩
      have h1 := hψ j
      rw [show sigma a b j = j by ext <;> simp [sigma, qi, j, ha]] at h1
      have e : ψ ((2 : K) • j) = ψ (algebraMap K _ (ψ j).trace) := by
        rw [map_smul, two_smul, AlgEquiv.commutes]
        nth_rw 2 [h1]
        simp [adjugate_fin_two, trace_fin_two, algebraMap_eq_diagonal, ← Matrix.ext_iff, Fin.forall_fin_two, add_comm]
      exact h2 (by simpa [j] using congrArg QuaternionAlgebra.imJ (ψ.injective e))
    · have hu : IsUnit (qi a b) := ⟨⟨_, a⁻¹ • qi a b, by ext <;> simp [qi, ha], by ext <;> simp [qi, ha]⟩, rfl⟩
      have key (g : V → V → ℍ[K,a,b]) : IsSkewHermitian star g ↔ IsHermitian (sigma a b) (fun x y => qi a b * g x y) := by
        simp only [IsSkewHermitian, IsHermitian, IsSesquilinear, s3, s5, mul_assoc, ← mul_add, hu.mul_right_inj]
      refine ⟨key f, fun hf => ?_⟩
      obtain ⟨u, hu⟩ := hu
      exact ⟨fun x y => ↑u⁻¹ * f x y, (key _).2 (by simpa [← hu]), by simp [← hu]⟩
    · set d : Fin 3 → ℍ[K,a,b] := ![qi a b, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
      have hd m : star (d m) = -d m := by fin_cases m <;> ext <;> simp [d, qi]
      have e : (![⟨a, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, a, 0⟩] : Fin 3 → ℍ[K,a,b]) = fun m => qi a b * d m := by
        ext1 m; fin_cases m <;> ext <;> simp [d, qi]
      simp [e, IsSkewHermitian, IsSesquilinear, diagForm, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.sum_mul, mul_assoc, s3, hd]

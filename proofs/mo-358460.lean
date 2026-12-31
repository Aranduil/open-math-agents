import OMAStatements.S_mo_358460
import Mathlib

open OMA.S_mo_358460

theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  intro G _ _ n _ _ ρ w f
  unfold OMA.S_mo_358460.fourier OMA.S_mo_358460.laplacian
  have key : ∀ g : G, ∑ x, f (g⁻¹ * x) • (ρ x : Matrix n n ℂ) =
      (ρ g : Matrix n n ℂ) * ∑ y, f y • (ρ y : Matrix n n ℂ) := by
    intro g
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun y => ?_)).symm
    simp [Matrix.mul_smul, map_mul]
  have e1 : ∀ x : G, (∑ g, w g * (f x - f (g⁻¹ * x))) • (ρ x : Matrix n n ℂ) =
      (∑ g, w g) • (f x • (ρ x : Matrix n n ℂ)) - ∑ g, w g • (f (g⁻¹ * x) • (ρ x : Matrix n n ℂ)) := by
    intro x
    rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_sub, sub_smul, mul_smul, mul_smul]
  simp_rw [e1]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.smul_sum, key]
  rw [sub_mul, smul_mul_assoc, one_mul, Finset.sum_mul]
  simp only [smul_mul_assoc]

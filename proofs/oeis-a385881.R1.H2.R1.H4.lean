import OMAReductions.R_oeis_a385881_R1_H2_R1
import Mathlib

/-!
# A rational root suffices for halving in the minus family
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-/
open OMA.S_oeis_a385881 WeierstrassCurve Polynomial
namespace MinusFamily

theorem rootless (n : ℕ) (hn : 43 ≤ n) (x : ℚ) :
    x^3 - n*x - n ≠ 0 := by
  intro eq
  let f : ℤ[X] := X^3 - (C 3 * X^2 + C ((n:ℤ)-3) * X + 1)
  have mon : f.Monic := by
    apply monic_X_pow_sub
    compute_degree!
  have root : aeval (x+1) f = 0 := by
    simp only [f,map_pow,map_sub,map_add,map_mul,aeval_X,aeval_C,map_one]
    norm_num [Int.castRingHom,algebraMap_int_eq]
    linear_combination eq
  obtain ⟨k,hk,dk⟩ := exists_integer_of_is_root_of_monic mon root
  have ku : IsUnit k := by
    apply isUnit_of_dvd_one
    simpa [f,← coeff_zero_eq_eval_zero] using dk
  have l : (43 : ℚ) ≤ n := by exact_mod_cast hn
  rcases Int.isUnit_iff.mp ku with rfl|rfl
  · norm_num at hk
    rw [hk] at eq
    linarith
  · norm_num at hk
    rw [show x = -2 by linarith] at eq
    linarith

theorem elliptic (n : ℕ) (hn : 43 ≤ n) : (curve n).IsElliptic := by
  have low : (43 : ℚ) ≤ n := by exact_mod_cast hn
  have disc : (curve n).Δ = 16*(n:ℚ)^2*(4*n-27) := by
    simp [curve, Δ, b₂, b₄, b₆, b₈]
    ring
  rw [isElliptic_iff,disc,isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by linarith))) (by linarith)

end MinusFamily

open MinusFamily

theorem OMA.solution : OMA.R_oeis_a385881_R1_H2_R1.H4 := by
  rintro n hn u v h ⟨x,hx⟩
  have inst := elliptic n hn
  have hP : v^2 = u^3-n*u-n := by
    have a := (Affine.equation_iff u v).mp (Affine.equation_iff_nonsingular.mpr h)
    simp [curve] at a
    linear_combination a
  have hv : v ≠ 0 := fun hv => rootless n hn u (by rw [← hP,hv];norm_num)
  let y := ((3*x^2-n)*(x-u)-2*(x^3-n*x-n))/(2*v)
  have hy : y^2 = x^3-n*x-n := by
    unfold y
    field_simp
    linear_combination (x-u)^2 * hx - 4*(x^3-n*x-n)*hP
  have ny : y ≠ 0 := fun hz => rootless n hn x (by rw [← hy,hz];norm_num)
  have hQ : (curve n).Nonsingular x y := by
    rw [← Affine.equation_iff_nonsingular,Affine.equation_iff]
    simp [curve]
    linear_combination hy
  have nneg : y ≠ (curve n).negY x y := by
    simp [curve,Affine.negY]
    exact fun he => ny (by linarith)
  let m := (3*x^2 - n)/(2*y)
  have hm : (curve n).slope x x y y = m := by
    rw [Affine.slope_of_Y_ne rfl nneg]
    simp [curve,m,Affine.negY]
    ring
  have hX : (curve n).addX x x m = u := by
    simp [Affine.addX,curve,m]
    field_simp
    linear_combination hx - 4*(2*x+u)*hy
  have hY : (curve n).addY x x y m = v := by
    rw [Affine.addY,Affine.negAddY,hX]
    have he : 2*v*y = (3*x^2-n)*(x-u)-2*(x^3-n*x-n) := by
      unfold y
      field_simp
    simp [curve,Affine.negY,m]
    field_simp
    linear_combination -he - 2*hy
  refine ⟨Affine.Point.some x y hQ,?_⟩
  rw [Affine.Point.add_some (fun e => nneg e.2)]
  congr 1
  · rw [hm,hX]
  · rw [hm,hY]

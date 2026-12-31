import OMAReductions.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1_H1

open Matrix Finset
open scoped ComplexOrder

theorem prove_h1 : OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n k A hA hz D
  let hH := hA.1
  let V : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let lam : Fin n → ℝ := hH.eigenvalues
  have hspec : A = V * diagonal (fun a => (lam a : ℂ)) * Vᴴ := by
    have h := hH.spectral_theorem
    simpa [V, lam, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
      Function.comp_def] using h
  have hVV : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hquad (a : Fin n) :
      (star (fun i => V i a) ⬝ᵥ (A.mulVec (fun i => V i a))) = (lam a : ℂ) := by
    have h1 : (star (fun i => V i a) ⬝ᵥ (A.mulVec (fun i => V i a))) = (Vᴴ * A * V) a a := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [h1, hspec]
    have hdiag : Vᴴ * (V * diagonal (fun b => (lam b : ℂ)) * Vᴴ) * V =
        diagonal (fun b => (lam b : ℂ)) := by
      calc Vᴴ * (V * diagonal (fun b => (lam b : ℂ)) * Vᴴ) * V
          = (Vᴴ * V) * diagonal (fun b => (lam b : ℂ)) * (Vᴴ * V) := by simp [Matrix.mul_assoc]
        _ = diagonal (fun b => (lam b : ℂ)) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag, Matrix.diagonal_apply_eq]
  have hnonneg (a : Fin n) : 0 ≤ lam a := by
    have h := hA.2 (fun i => V i a)
    rw [hquad a, Complex.ofReal_re] at h
    exact h
  let C : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun a i => (Real.sqrt (lam a) : ℂ) * star (V i a)
  have hAC : A = Cᴴ * C := by
    ext i j
    rw [hspec, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [C, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    have hsq : (Real.sqrt (lam a) : ℂ) * (Real.sqrt (lam a) : ℂ) = (lam a : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hnonneg a)
    rw [← hsq]
    ring
  have hCz : C *ᵥ (fun _ => 1) = 0 :=
    (Matrix.conjTranspose_mul_self_mulVec_eq_zero C (fun _ => 1)).mp (hAC ▸ hz)
  have hCD : C * D = C := by
    dsimp only [D]
    rw [mul_sub, mul_one, sub_eq_self]
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [Matrix.vecMulVec_apply, one_mul, ← Finset.sum_mul]
    have hCi : (∑ m : Fin n, C i m) = (C *ᵥ (fun _ => 1)) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hCi, hCz, Pi.zero_apply, zero_mul]
  refine ⟨C, ?_⟩
  rw [hCD, hAC]

end OMA.P_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1.H1 :=
  OMA.P_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1_H1.prove_h1

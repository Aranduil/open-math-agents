import OMAStatements.S_mo_339067
import Mathlib

open scoped Kronecker

namespace MO339067

variable {n : ℕ}

abbrev ι (n : ℕ) := Fin n × Fin n

noncomputable def F (n : ℕ) : Matrix (ι n) (ι n) ℂ := (Equiv.prodComm (Fin n) (Fin n)).toPEquiv.toMatrix

lemma FF : (F n) * (F n) = 1 := by
  unfold F
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [PEquiv.toMatrix_apply, Matrix.one_apply, Equiv.toPEquiv_apply, Matrix.submatrix_apply]
  by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2]

lemma starF : star (F n) = (F n) := by
  unfold F
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.star_eq_conjTranspose, PEquiv.toMatrix_apply, eq_comm]
  by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2]

lemma FKF (a : Matrix (Fin n) (Fin n) ℂ) :
    (F n) * (a ⊗ₖ 1) * (F n) = (1 ⊗ₖ a) := by
  unfold F
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.kronecker_apply, mul_comm]

noncomputable def U (n : ℕ) (c : ℂ) : Matrix (ι n) (ι n) ℂ :=
  ((1 + c) / 2) • 1 + ((1 - c) / 2) • (F n)

lemma U_mul (a b : ℂ) : U n a * U n b = U n (a*b) := by
  simp only [U,add_mul,mul_add,smul_mul_smul,one_mul,mul_one,FF]
  module

lemma UsU (c : ℂ) (hc : star c * c = 1) : star (U n c) * U n c = 1 := by
  have h : star (U n c) = U n (star c) := by
    unfold U
    rw [star_add,star_smul,star_smul,star_one,starF]
    congr 2 <;> simp [map_div₀]
  rw [h,U_mul,hc]
  simp [U]

lemma UUs (c : ℂ) (hc : star c * c = 1) : U n c * star (U n c) = 1 := by
  exact mul_eq_one_comm.mp (UsU c hc)

noncomputable def cj (c : ℂ) (hc : star c * c = 1) :
    Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (ι n) (ι n) ℂ where
  toFun a := U n c * (a ⊗ₖ 1) * star (U n c)
  map_one' := by
    simp only [Matrix.one_kronecker_one, mul_one]
    exact UUs c hc
  map_mul' a b := by
    simp only [← mul_assoc]
    rw [mul_assoc _ (star (U n c)), UsU c hc,mul_one,mul_assoc _ (a ⊗ₖ 1) (b ⊗ₖ 1),
      ← Matrix.mul_kronecker_mul,mul_one]
  map_zero' := by simp [Matrix.zero_kronecker]
  map_add' a b := by
    simp [Matrix.add_kronecker, mul_add, add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one,
      mul_smul_comm, smul_mul_assoc, mul_one]
    rw [UUs c hc]
  map_star' a := by
    simp [star_mul,mul_assoc,Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

lemma hc (t : ℝ) : star (Complex.exp (Real.pi * t * Complex.I)) *
    Complex.exp (Real.pi * t * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero
  simp [Complex.ext_iff]

noncomputable def α (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (ι n) (ι n) ℂ :=
  cj (Complex.exp (Real.pi * t * Complex.I)) (hc t)

lemma contU : Continuous fun t : ℝ => U n (Complex.exp (Real.pi * t * Complex.I)) := by
  unfold U
  fun_prop

lemma cont (a : Matrix (Fin n) (Fin n) ℂ) : Continuous fun t => α n t a := by
  exact (contU.matrix_mul continuous_const).matrix_mul contU.star

lemma at0 (a : Matrix (Fin n) (Fin n) ℂ) : α n 0 a = (a ⊗ₖ 1) := by
  simp [α,cj,U]

lemma at1 (a : Matrix (Fin n) (Fin n) ℂ) : α n 1 a = (1 ⊗ₖ a) := by
  simp [α,cj,U,Complex.exp_pi_mul_I,starF,FKF]

end MO339067

theorem OMA.solution : type_of% @OMA.S_mo_339067.main := fun _ =>
  ⟨MO339067.α _, MO339067.cont, MO339067.at0, MO339067.at1⟩

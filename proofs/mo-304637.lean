import OMAStatements.S_mo_304637
import Mathlib

-- Proof of the asker guess. A matrix in SO_3 commutes with cross products, so each rotation is
-- fixed by its values on x and on its axis; if B * A = C, dot product bookkeeping and the Gram
-- determinant give det(x, y, z) ^ 2 * (1 - x . y) = 0, so y lies in the plane of x and z.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace Pr
open OMA.S_mo_304637 Matrix

variable {K : Type*} [Field K]

lemma dm (g : Matrix (Fin 3) (Fin 3) K) (hg : gᵀ * g = 1) (v w : Fin 3 → K) :
    (g *ᵥ v) ⬝ᵥ (g *ᵥ w) = v ⬝ᵥ w := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, hg, one_mulVec]

lemma ae (g : Matrix (Fin 3) (Fin 3) K) (hg : gᵀ * g = 1) (hd : g.det = 1) :
    g.adjugate = gᵀ := by
  have h2 : g * gᵀ = 1 := mul_eq_one_comm.mp hg
  calc g.adjugate = g.adjugate * (g * gᵀ) := by rw [h2, Matrix.mul_one]
    _ = (g.adjugate * g) * gᵀ := by rw [Matrix.mul_assoc]
    _ = gᵀ := by rw [adjugate_mul, hd, one_smul, Matrix.one_mul]

lemma cp (g : Matrix (Fin 3) (Fin 3) K) (a b : Fin 3 → K) :
    (g *ᵥ a) ⨯₃ (g *ᵥ b) = (g.adjugate)ᵀ *ᵥ (a ⨯₃ b) := by
  ext i
  fin_cases i <;>
    simp [adjugate_fin_three, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma sc (g : Matrix (Fin 3) (Fin 3) K) (hg : gᵀ * g = 1) (hd : g.det = 1)
    (a b : Fin 3 → K) : g *ᵥ (a ⨯₃ b) = (g *ᵥ a) ⨯₃ (g *ᵥ b) := by
  rw [cp, ae g hg hd, transpose_transpose]

lemma dc (x z v : Fin 3 → K) :
    ((x ⬝ᵥ x) * (z ⬝ᵥ z) - (x ⬝ᵥ z) ^ 2) • v =
      ((v ⬝ᵥ x) * (z ⬝ᵥ z) - (x ⬝ᵥ z) * (v ⬝ᵥ z)) • x
        + ((v ⬝ᵥ z) * (x ⬝ᵥ x) - (x ⬝ᵥ z) * (v ⬝ᵥ x)) • z
        + (v ⬝ᵥ (x ⨯₃ z)) • (x ⨯₃ z) := by
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

lemma uq (g h : Matrix (Fin 3) (Fin 3) K) (hg : gᵀ * g = 1) (hgd : g.det = 1)
    (hh : hᵀ * h = 1) (hhd : h.det = 1) (x n : Fin 3 → K)
    (hs : (x ⬝ᵥ x) * (n ⬝ᵥ n) - (x ⬝ᵥ n) ^ 2 ≠ 0)
    (h1 : g *ᵥ x = h *ᵥ x) (h2 : g *ᵥ n = h *ᵥ n) : g = h := by
  have h3 : g *ᵥ (x ⨯₃ n) = h *ᵥ (x ⨯₃ n) := by
    rw [sc g hg hgd, sc h hh hhd, h1, h2]
  have hv : ∀ v, g *ᵥ v = h *ᵥ v := by
    intro v
    have e := congrArg (fun w => g *ᵥ w) (dc x n v)
    have e2 := congrArg (fun w => h *ᵥ w) (dc x n v)
    simp only [mulVec_add, mulVec_smul] at e e2
    rw [h1, h2, h3, ← e2] at e
    exact smul_right_injective _ hs e
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa [Matrix.toLin'_apply] using hv v)

lemma ky (u x y z : Fin 3 → K) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1)
    (hun1 : u ⬝ᵥ x ⨯₃ y = x ⨯₃ z ⬝ᵥ x ⨯₃ y)
    (hun2 : u ⬝ᵥ y ⨯₃ z = x ⨯₃ z ⬝ᵥ y ⨯₃ z)
    (hF3 : u ⬝ᵥ y ⨯₃ (x ⨯₃ y)
      = x ⨯₃ z ⬝ᵥ x ⨯₃ (x ⨯₃ y)) :
    (x ⬝ᵥ y ⨯₃ z) ^ 2 * (1 - x ⬝ᵥ y) = 0 := by
  have E1 : (x ⬝ᵥ y ⨯₃ z) * (u ⬝ᵥ x) = (u ⬝ᵥ y ⨯₃ z) * (x ⬝ᵥ x)
      + (u ⬝ᵥ z ⨯₃ x) * (x ⬝ᵥ y) + (u ⬝ᵥ x ⨯₃ y) * (x ⬝ᵥ z) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have E2 : (x ⬝ᵥ y ⨯₃ z) * (u ⬝ᵥ y) = (u ⬝ᵥ y ⨯₃ z) * (x ⬝ᵥ y)
      + (u ⬝ᵥ z ⨯₃ x) * (y ⬝ᵥ y) + (u ⬝ᵥ x ⨯₃ y) * (y ⬝ᵥ z) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have L1 : x ⨯₃ z ⬝ᵥ x ⨯₃ y
      = (x ⬝ᵥ x) * (y ⬝ᵥ z) - (x ⬝ᵥ y) * (x ⬝ᵥ z) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have L2 : x ⨯₃ z ⬝ᵥ y ⨯₃ z
      = (x ⬝ᵥ y) * (z ⬝ᵥ z) - (x ⬝ᵥ z) * (y ⬝ᵥ z) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have F3l : u ⬝ᵥ y ⨯₃ (x ⨯₃ y)
      = (y ⬝ᵥ y) * (u ⬝ᵥ x) - (x ⬝ᵥ y) * (u ⬝ᵥ y) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have F3r : x ⨯₃ z ⬝ᵥ x ⨯₃ (x ⨯₃ y)
      = (x ⬝ᵥ x) * (x ⬝ᵥ y ⨯₃ z) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have G : (x ⬝ᵥ y ⨯₃ z) ^ 2 = (x ⬝ᵥ x) * (y ⬝ᵥ y) * (z ⬝ᵥ z)
      + 2 * (x ⬝ᵥ y) * (y ⬝ᵥ z) * (x ⬝ᵥ z) - (x ⬝ᵥ x) * (y ⬝ᵥ z) ^ 2
      - (y ⬝ᵥ y) * (x ⬝ᵥ z) ^ 2 - (z ⬝ᵥ z) * (x ⬝ᵥ y) ^ 2 := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  rw [hx] at E1 L1 F3r
  rw [hy] at E2 F3l
  rw [hz] at L2
  rw [hx, hy, hz] at G
  linear_combination E1 - (x ⬝ᵥ y) * E2 - (x ⬝ᵥ y ⨯₃ z) * hF3
    - (x ⬝ᵥ y ⨯₃ z) * F3r + (x ⬝ᵥ y ⨯₃ z) * F3l
    + (1 - (x ⬝ᵥ y) ^ 2) * (L2 + hun2)
    + ((x ⬝ᵥ z) - (x ⬝ᵥ y) * (y ⬝ᵥ z)) * (L1 + hun1) - (x ⬝ᵥ y) * G

theorem solution (K : Type) [Field K] [Fintype K] (_hK : ringChar K ≠ 2)
    (x y z : Fin 3 → K) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1)
    (hxy : (x ⬝ᵥ y) ^ 2 ≠ 1) (hyz : (y ⬝ᵥ z) ^ 2 ≠ 1) (hxz : (x ⬝ᵥ z) ^ 2 ≠ 1)
    (A B C : Matrix (Fin 3) (Fin 3) K) (hA : IsCircleRotation x y A)
    (hB : IsCircleRotation y z B) (hC : IsCircleRotation x z C) :
    B * A = C ↔ y ∈ Submodule.span K {x, z} := by
  obtain ⟨hAo, hAd, hAx, hAn⟩ := hA
  obtain ⟨hBo, hBd, hBy, hBn⟩ := hB
  obtain ⟨hCo, hCd, hCx, hCn⟩ := hC
  have hs3 : 1 - (x ⬝ᵥ z) ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
  constructor
  · intro hBA
    have hBu : B *ᵥ (A *ᵥ x ⨯₃ z) = x ⨯₃ z := by
      rw [mulVec_mulVec, hBA, hCn]
    have hun1 : (A *ᵥ x ⨯₃ z) ⬝ᵥ x ⨯₃ y
        = x ⨯₃ z ⬝ᵥ x ⨯₃ y := by
      have := dm A hAo (x ⨯₃ z) (x ⨯₃ y)
      rwa [hAn] at this
    have hun2 : (A *ᵥ x ⨯₃ z) ⬝ᵥ y ⨯₃ z
        = x ⨯₃ z ⬝ᵥ y ⨯₃ z := by
      have := dm B hBo (A *ᵥ x ⨯₃ z) (y ⨯₃ z)
      rw [hBu, hBn] at this
      exact this.symm
    have hF3 : (A *ᵥ x ⨯₃ z) ⬝ᵥ y ⨯₃ (x ⨯₃ y)
        = x ⨯₃ z ⬝ᵥ x ⨯₃ (x ⨯₃ y) := by
      have := dm A hAo (x ⨯₃ z) (x ⨯₃ (x ⨯₃ y))
      rwa [sc A hAo hAd x (x ⨯₃ y), hAx, hAn] at this
    have hk := ky _ x y z hx hy hz hun1 hun2 hF3
    have hc1 : 1 - x ⬝ᵥ y ≠ 0 := by
      intro h
      apply hxy
      have h1 : x ⬝ᵥ y = 1 := by linear_combination -h
      rw [h1]
      norm_num
    have hd : x ⬝ᵥ y ⨯₃ z = 0 := by
      have := (mul_eq_zero.mp hk).resolve_right hc1
      simpa using this
    have hyn : y ⬝ᵥ x ⨯₃ z = 0 := by
      have e : y ⬝ᵥ x ⨯₃ z = -(x ⬝ᵥ y ⨯₃ z) := by
        simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [e, hd, neg_zero]
    have hdec := dc x z y
    rw [hyn, zero_smul, add_zero, hx, hz] at hdec
    rw [Submodule.mem_span_pair]
    have hs : (1 : K) * 1 - (x ⬝ᵥ z) ^ 2 ≠ 0 := by rw [one_mul]; exact hs3
    refine ⟨((y ⬝ᵥ x) * 1 - (x ⬝ᵥ z) * (y ⬝ᵥ z)) / (1 * 1 - (x ⬝ᵥ z) ^ 2),
      ((y ⬝ᵥ z) * 1 - (x ⬝ᵥ z) * (y ⬝ᵥ x)) / (1 * 1 - (x ⬝ᵥ z) ^ 2), ?_⟩
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← hdec, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
  · intro hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    subst hab
    have hn1 : x ⨯₃ (a • x + b • z) = b • x ⨯₃ z := by
      ext i
      fin_cases i <;> simp [cross_apply] <;> ring
    have hn2 : (a • x + b • z) ⨯₃ z = a • x ⨯₃ z := by
      ext i
      fin_cases i <;> simp [cross_apply]
    have hdx : x ⬝ᵥ (a • x + b • z) = a * (x ⬝ᵥ x) + b * (x ⬝ᵥ z) := by
      simp [dotProduct_add, dotProduct_smul]
    have hdz : (a • x + b • z) ⬝ᵥ z = a * (x ⬝ᵥ z) + b * (z ⬝ᵥ z) := by
      simp [add_dotProduct, smul_dotProduct]
    have hdy : (a • x + b • z) ⬝ᵥ (a • x + b • z)
        = a ^ 2 * (x ⬝ᵥ x) + 2 * a * b * (x ⬝ᵥ z) + b ^ 2 * (z ⬝ᵥ z) := by
      simp [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_comm z x]
      ring
    have hb : b ≠ 0 := by
      intro hb0
      apply hxy
      rw [hdy, hb0, hx] at hy
      rw [hdx, hb0, hx]
      linear_combination hy
    have ha : a ≠ 0 := by
      intro ha0
      apply hyz
      rw [hdy, ha0, hz] at hy
      rw [hdz, ha0, hz]
      linear_combination hy
    have hA3 : A *ᵥ x ⨯₃ z = x ⨯₃ z := by
      rw [hn1, mulVec_smul] at hAn
      exact smul_right_injective _ hb hAn
    have hB3 : B *ᵥ x ⨯₃ z = x ⨯₃ z := by
      rw [hn2, mulVec_smul] at hBn
      exact smul_right_injective _ ha hBn
    have e1 : x ⬝ᵥ x ⨯₃ z = 0 := by
      simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    have e2 : x ⨯₃ z ⬝ᵥ x ⨯₃ z = (x ⬝ᵥ x) * (z ⬝ᵥ z) - (x ⬝ᵥ z) ^ 2 := by
      simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    refine uq (B * A) C ?_ ?_ hCo hCd x (x ⨯₃ z) ?_ ?_ ?_
    · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B A, hBo, Matrix.one_mul, hAo]
    · rw [det_mul, hBd, hAd, one_mul]
    · rw [e1, e2, hx, hz]
      simpa using hs3
    · rw [← mulVec_mulVec, hAx, hBy, hCx]
    · rw [← mulVec_mulVec, hA3, hB3, hCn]

end Pr

theorem OMA.solution : type_of% @OMA.S_mo_304637.main := Pr.solution

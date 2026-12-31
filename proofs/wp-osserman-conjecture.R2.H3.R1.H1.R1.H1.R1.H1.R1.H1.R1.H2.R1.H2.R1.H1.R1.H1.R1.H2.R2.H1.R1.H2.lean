import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1
import Mathlib

/-
The relation M(y) M(z) M(y) = <y,z> M(y) - <Jy,z> M(Jy) is the relation of the operators exterior
multiplication on the second exterior power of complex five-space.
1. Dat: polarized relations, the sum of the squares A_s^2 is 6 (1 - e e^T) by a trace computation, and
   I = (1/6) sum A_(Js) A_s is a complex structure on the complement of e with I M(y) = M(Jy) = - M(y) I.
2. Fr: a unit vector o killed by M(p) and M(r) plays the role of the decomposable form p wedge r.
3. phi a y is the image of a wedge y, written with M(p), M(r), M(a), M(y) applied to o. It is skew, it is
   killed by M(y), and its norm is the norm of a wedge y.
4. final: a trace argument gives the square relation.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2

open scoped BigOperators Matrix

abbrev V10 := Fin 10 → ℝ
abbrev V21 := Fin 21 → ℝ
abbrev M21 := Matrix (Fin 21) (Fin 21) ℝ

def jy (J : Matrix (Fin 10) (Fin 10) ℝ) (y : V10) : V10 := y ᵥ* J

section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem mv_sym {S : Matrix n n ℝ} (hS : S.transpose = S) (x y : n → ℝ) :
    (S *ᵥ x) ⬝ᵥ y = x ⬝ᵥ S *ᵥ y := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]

theorem sym_zero (S : Matrix n n ℝ) (hS : S.transpose = S) (h : ∀ x, x ⬝ᵥ S *ᵥ x = 0) : S = 0 := by
  have key : ∀ x y, x ⬝ᵥ S *ᵥ y = 0 := by
    intro x y
    have h1 := h (x + y)
    have h2 : y ⬝ᵥ S *ᵥ x = x ⬝ᵥ S *ᵥ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, h x, h y, h2] at h1
    linarith
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  simpa using this

/-- a symmetric matrix K with trace K^2 = 0 vanishes -/
theorem tr_sq_zero (K : Matrix n n ℝ) (hK : K.transpose = K) (h : (K * K).trace = 0) : K = 0 := by
  have h1 : ∑ i, ∑ j, K i j ^ 2 = 0 := by
    rw [← h, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : K j i = K i j := congrFun (congrFun hK i) j
    rw [this]; ring
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (K i j))).1 h1 i
    (Finset.mem_univ i)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (K i j))).1 h2 j (Finset.mem_univ j)
  exact pow_eq_zero_iff two_ne_zero |>.1 h3
end

structure Dat (M : V10 → M21) (J : Matrix (Fin 10) (Fin 10) ℝ) (e : V21) : Prop where
  add : ∀ y z, M (y + z) = M y + M z
  smul : ∀ (c : ℝ) y, M (c • y) = c • M y
  sym : ∀ y, (M y).transpose = M y
  tr : ∀ y, (M y * M y).trace = 12 * (y ⬝ᵥ y)
  ee : e ⬝ᵥ e = 1
  ker : ∀ y, M y *ᵥ e = 0
  hJ : J.transpose = -J
  hJJ : J * J = -1
  R : ∀ y z, M y * M z * M y = (y ⬝ᵥ z) • M y - (jy J y ⬝ᵥ z) • M (jy J y)

namespace Dat
variable {M : V10 → M21} {J : Matrix (Fin 10) (Fin 10) ℝ} {e : V21}

theorem j_add (y z : V10) : jy J (y + z) = jy J y + jy J z := Matrix.add_vecMul _ _ _
theorem j_smul (c : ℝ) (y : V10) : jy J (c • y) = c • jy J y := Matrix.smul_vecMul _ _ _
theorem jjy (h : Dat M J e) (y : V10) : jy J (jy J y) = -y := by
  simp only [jy, Matrix.vecMul_vecMul, h.hJJ, Matrix.vecMul_neg, Matrix.vecMul_one]
theorem jip (h : Dat M J e) (y z : V10) : jy J y ⬝ᵥ z = -(y ⬝ᵥ jy J z) := by
  have h1 : jy J z = -(J *ᵥ z) := by
    simp only [jy]; rw [← Matrix.mulVec_transpose, h.hJ, Matrix.neg_mulVec]
  rw [h1, dotProduct_neg, neg_neg, jy, ← Matrix.dotProduct_mulVec]
theorem jself (h : Dat M J e) (y : V10) : jy J y ⬝ᵥ y = 0 := by
  have h1 := h.jip y y
  rw [dotProduct_comm y] at h1; linarith
theorem jjip (h : Dat M J e) (y z : V10) : jy J y ⬝ᵥ jy J z = y ⬝ᵥ z := by
  rw [h.jip, h.jjy, dotProduct_neg, neg_neg]
theorem neg (h : Dat M J e) (y : V10) : M (-y) = -M y := by
  have := h.smul (-1) y; simpa using this
theorem zero (h : Dat M J e) : M 0 = 0 := by
  have := h.smul 0 0; simpa using this
theorem sub (h : Dat M J e) (y z : V10) : M (y - z) = M y - M z := by
  rw [sub_eq_add_neg, h.add, h.neg, sub_eq_add_neg]

theorem cube (h : Dat M J e) (y : V10) : M y * M y * M y = (y ⬝ᵥ y) • M y := by
  rw [h.R, h.jself, zero_smul, sub_zero]

theorem L2 (h : Dat M J e) (y z w : V10) : M y * M z * M w + M w * M z * M y =
    (y ⬝ᵥ z) • M w + (w ⬝ᵥ z) • M y - (jy J y ⬝ᵥ z) • M (jy J w) - (jy J w ⬝ᵥ z) • M (jy J y) := by
  have h1 := h.R (y + w) z
  have h2 := h.R y z
  have h3 := h.R w z
  simp only [h.add, j_add, add_dotProduct] at h1
  have h4 : M y * M z * M w + M w * M z * M y =
      (M y + M w) * M z * (M y + M w) - M y * M z * M y - M w * M z * M w := by noncomm_ring
  rw [h4, h1, h2, h3]; module

theorem L1 (h : Dat M J e) (y z : V10) : M y * M y * M z + M z * M y * M y =
    (y ⬝ᵥ y) • M z + (y ⬝ᵥ z) • M y + (jy J y ⬝ᵥ z) • M (jy J y) := by
  have h1 := h.L2 y y z
  rw [h.jself, dotProduct_comm z y, h.jip z y, dotProduct_comm z (jy J y)] at h1
  rw [h1]; module

theorem E1 (h : Dat M J e) (y : V10) : M y * M (jy J y) * M y = -((y ⬝ᵥ y) • M (jy J y)) := by
  rw [h.R, h.jjip, dotProduct_comm y, h.jself, zero_smul, zero_sub]
theorem E1' (h : Dat M J e) (y : V10) : M (jy J y) * M y * M (jy J y) = -((y ⬝ᵥ y) • M y) := by
  rw [h.R, h.jself, h.jjy, neg_dotProduct, h.neg, zero_smul, zero_sub, smul_neg, neg_smul, neg_neg]

theorem E2 (h : Dat M J e) (y : V10) : M (jy J y) * M (jy J y) = M y * M y := by
  by_cases hy : y ⬝ᵥ y = 0
  · have : y = 0 := dotProduct_self_eq_zero.1 hy
    subst this; simp [jy]
  · have h1 : (y ⬝ᵥ y) • (M (jy J y) * M (jy J y)) = (y ⬝ᵥ y) • (M y * M y) := by
      have a1 := congrArg (fun X => M (jy J y) * X) (h.E1 y)
      have a2 := congrArg (fun X => X * M y) (h.E1' y)
      simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc] at a1 a2
      rw [a1] at a2
      exact neg_injective a2
    exact smul_right_injective _ hy h1

/-- M(z) M(jy) = - M(jz) M(y) -/
theorem L3 (h : Dat M J e) (y z : V10) : M z * M (jy J y) = -(M (jy J z) * M y) := by
  by_cases hy : y ⬝ᵥ y = 0
  · have : y = 0 := dotProduct_self_eq_zero.1 hy
    subst this; simp [jy, h.zero]
  · have a := congrArg (fun X => X * M y) (h.L2 z y (jy J y))
    have b1 : M z * M y * M (jy J y) * M y = -((y ⬝ᵥ y) • (M z * M (jy J y))) := by
      have := congrArg (fun X => M z * X) (h.E1 y)
      simpa [Matrix.mul_assoc] using this
    have b2 : M (jy J y) * M y * M z * M y =
        (y ⬝ᵥ z) • (M (jy J y) * M y) - (jy J y ⬝ᵥ z) • (M y * M y) := by
      have := congrArg (fun X => M (jy J y) * X) (h.R y z)
      simp only [Matrix.mul_sub, Matrix.mul_smul, h.E2] at this
      rw [← this]; simp only [Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, b1, b2, h.jjy, h.neg, h.jself,
      neg_dotProduct, Matrix.neg_mul, zero_smul, add_zero] at a
    have c1 : jy J z ⬝ᵥ y = -(jy J y ⬝ᵥ z) := by rw [h.jip, dotProduct_comm]
    rw [c1, dotProduct_comm z y] at a
    have d : (y ⬝ᵥ y) • (M z * M (jy J y)) = (y ⬝ᵥ y) • (-(M (jy J z) * M y)) := by
      have e1 : (y ⬝ᵥ y) • (M z * M (jy J y)) = -(-((y ⬝ᵥ y) • (M z * M (jy J y))) +
        ((y ⬝ᵥ z) • (M (jy J y) * M y) - (jy J y ⬝ᵥ z) • (M y * M y))) +
        ((y ⬝ᵥ z) • (M (jy J y) * M y) - (jy J y ⬝ᵥ z) • (M y * M y)) := by abel
      rw [e1, a]; module
    exact smul_right_injective _ hy d

theorem trp (h : Dat M J e) (y z : V10) : (M y * M z).trace = 12 * (y ⬝ᵥ z) := by
  have h1 := h.tr (y + z)
  rw [h.add] at h1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, h.tr, dotProduct_add, add_dotProduct] at h1
  rw [Matrix.trace_mul_comm (M z), dotProduct_comm z y] at h1
  linarith

theorem tr4 (h : Dat M J e) (y z : V10) : ((M y * M y) * (M z * M z)).trace =
    6 * ((y ⬝ᵥ y) * (z ⬝ᵥ z) + (y ⬝ᵥ z) ^ 2 + (jy J y ⬝ᵥ z) ^ 2) := by
  have h1 := congrArg (fun X => (X * M z).trace) (h.L1 y z)
  simp only [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, h.trp, smul_eq_mul] at h1
  have h2 : (M z * M y * M y * M z).trace = ((M y * M y) * (M z * M z)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have h3 : (M y * M y * M z * M z).trace = ((M y * M y) * (M z * M z)).trace := by simp only [Matrix.mul_assoc]
  rw [h2, h3] at h1
  linarith

def f (s : Fin 10) : V10 := Pi.single s 1
theorem ff (s t : Fin 10) : f s ⬝ᵥ f t = if s = t then 1 else 0 := by
  simp [f, Pi.single_apply, eq_comm]
theorem jf (s t : Fin 10) : jy J (f s) ⬝ᵥ f t = J s t := by simp [f, jy]

noncomputable def Om (M : V10 → M21) : M21 := ∑ s, M (f s) * M (f s)
noncomputable def Pe (e : V21) : M21 := Matrix.vecMulVec e e

theorem MPe (h : Dat M J e) (y : V10) : M y * Pe e = 0 := by
  rw [Pe, Matrix.mul_vecMulVec, h.ker, Matrix.zero_vecMulVec]
theorem Pes : (Pe e).transpose = Pe e := by rw [Pe, Matrix.transpose_vecMulVec]
theorem PeM (h : Dat M J e) (y : V10) : Pe e * M y = 0 := by
  have := congrArg Matrix.transpose (h.MPe y)
  rwa [Matrix.transpose_mul, Pes, h.sym, Matrix.transpose_zero] at this
theorem PePe (h : Dat M J e) : Pe e * Pe e = Pe e := by
  rw [Pe, Matrix.vecMulVec_mul_vecMulVec, h.ee]; simp
theorem trPe (h : Dat M J e) : (Pe e).trace = 1 := by rw [Pe, Matrix.trace_vecMulVec, h.ee]

theorem sumJ (h : Dat M J e) : ∑ t, ∑ s, J s t ^ 2 = 10 := by
  rw [Finset.sum_comm]
  have h1 : (J * J.transpose).trace = 10 := by rw [h.hJ, Matrix.mul_neg, h.hJJ, neg_neg]; simp
  rw [← h1, Matrix.trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [Matrix.transpose_apply]; ring

theorem OmE (h : Dat M J e) : Om M = (6:ℝ) • (1 - Pe e) := by
  have o1 : (Om M).trace = 120 := by
    rw [Om, Matrix.trace_sum]; simp only [h.tr, ff]; norm_num
  have o2 : (Om M * Om M).trace = 720 := by
    simp only [Om, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, h.tr4, ff, jf]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, h.sumJ]
    norm_num [Finset.sum_ite_eq]
  have o3 : Om M * Pe e = 0 := by
    rw [Om, Finset.sum_mul]; exact Finset.sum_eq_zero fun s _ => by rw [Matrix.mul_assoc, h.MPe, Matrix.mul_zero]
  have o4 : Pe e * Om M = 0 := by
    rw [Om, Finset.mul_sum]; exact Finset.sum_eq_zero fun s _ => by rw [← Matrix.mul_assoc, h.PeM, Matrix.zero_mul]
  have o5 : (Om M).transpose = Om M := by
    rw [Om, Matrix.transpose_sum]; exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_mul, h.sym]
  rw [← sub_eq_zero]
  refine tr_sq_zero _ ?_ ?_
  · rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sub, Pes, o5, Matrix.transpose_one]
  · have : (Om M - (6:ℝ) • (1 - Pe e)) * (Om M - (6:ℝ) • (1 - Pe e)) =
        Om M * Om M - (12:ℝ) • Om M + (36:ℝ) • (1 - Pe e) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, o3, o4, h.PePe,
        Matrix.one_mul, Matrix.mul_one]
      module
    rw [this, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub, o1, o2,
      h.trPe, Matrix.trace_one]
    norm_num

/-- the complex structure on the orthogonal complement of e -/
noncomputable def I (M : V10 → M21) (J : Matrix (Fin 10) (Fin 10) ℝ) : M21 :=
  (1/6 : ℝ) • ∑ s, M (jy J (f s)) * M (f s)

theorem It (h : Dat M J e) : (I M J).transpose = -I M J := by
  rw [I, Matrix.transpose_smul, Matrix.transpose_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.transpose_mul, h.sym, h.sym, h.L3]

theorem IM (h : Dat M J e) (y : V10) : I M J * M y = M (jy J y) := by
  have h1 : ∀ s, M (jy J (f s)) * M (f s) * M y = M (f s) * M (f s) * M (jy J y) := by
    intro s
    have a : M (jy J (f s)) * M (f s) = -(M (f s) * M (jy J (f s))) := by rw [h.L3, neg_neg]
    have b : M (jy J (f s)) * M y = -(M (f s) * M (jy J y)) := by rw [h.L3, neg_neg]
    rw [a, Matrix.neg_mul, Matrix.mul_assoc, b, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [I, Matrix.smul_mul, Finset.sum_mul]
  simp only [h1]
  rw [← Finset.sum_mul]
  have := h.OmE
  rw [Om] at this
  rw [this, Matrix.smul_mul, Matrix.sub_mul, h.PeM, sub_zero, Matrix.one_mul, smul_smul]
  norm_num

theorem MI (h : Dat M J e) (y : V10) : M y * I M J = -M (jy J y) := by
  have := congrArg Matrix.transpose (h.IM y)
  rw [Matrix.transpose_mul, h.sym, h.sym, h.It, Matrix.mul_neg] at this
  rw [← this, neg_neg]

theorem II (h : Dat M J e) : I M J * I M J = -(1 - Pe e) := by
  have h1 : I M J * I M J = (1/6:ℝ) • ∑ s, -(M (f s) * M (f s)) := by
    nth_rw 2 [I]
    rw [Matrix.mul_smul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Matrix.mul_assoc, h.IM, h.jjy, h.neg, Matrix.neg_mul]
  have := h.OmE
  rw [Om] at this
  rw [h1, Finset.sum_neg_distrib, this, smul_neg, smul_smul]
  norm_num

end Dat

namespace Dat
variable {M : V10 → M21} {J : Matrix (Fin 10) (Fin 10) ℝ} {e : V21}

theorem mdot (h : Dat M J e) (y : V10) (x z : V21) : (M y *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (M y *ᵥ z) := mv_sym (h.sym y) x z

theorem vL1 (h : Dat M J e) (y z : V10) (x : V21) :
    M y *ᵥ (M y *ᵥ (M z *ᵥ x)) + M z *ᵥ (M y *ᵥ (M y *ᵥ x)) =
    (y ⬝ᵥ y) • (M z *ᵥ x) + (y ⬝ᵥ z) • (M y *ᵥ x) + (jy J y ⬝ᵥ z) • (M (jy J y) *ᵥ x) := by
  have := congrArg (fun X => X *ᵥ x) (h.L1 y z)
  simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] using this
theorem vL2 (h : Dat M J e) (y z w : V10) (x : V21) :
    M y *ᵥ (M z *ᵥ (M w *ᵥ x)) + M w *ᵥ (M z *ᵥ (M y *ᵥ x)) =
    (y ⬝ᵥ z) • (M w *ᵥ x) + (w ⬝ᵥ z) • (M y *ᵥ x) - (jy J y ⬝ᵥ z) • (M (jy J w) *ᵥ x)
      - (jy J w ⬝ᵥ z) • (M (jy J y) *ᵥ x) := by
  have := congrArg (fun X => X *ᵥ x) (h.L2 y z w)
  simpa only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] using this
theorem vR (h : Dat M J e) (y z : V10) (x : V21) :
    M y *ᵥ (M z *ᵥ (M y *ᵥ x)) = (y ⬝ᵥ z) • (M y *ᵥ x) - (jy J y ⬝ᵥ z) • (I M J *ᵥ (M y *ᵥ x)) := by
  have := congrArg (fun X => X *ᵥ x) (h.R y z)
  rw [← h.IM] at this
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] using this
theorem vj (h : Dat M J e) (y : V10) (x : V21) : M (jy J y) *ᵥ x = I M J *ᵥ (M y *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, h.IM]
theorem vMI (h : Dat M J e) (y : V10) (x : V21) : M y *ᵥ (I M J *ᵥ x) = -(I M J *ᵥ (M y *ᵥ x)) := by
  rw [Matrix.mulVec_mulVec, h.MI, ← h.vj, Matrix.neg_mulVec]
theorem eM (h : Dat M J e) (y : V10) (x : V21) : e ⬝ᵥ (M y *ᵥ x) = 0 := by
  rw [← h.mdot, h.ker, zero_dotProduct]
theorem vII (h : Dat M J e) (x : V21) (hx : e ⬝ᵥ x = 0) : I M J *ᵥ (I M J *ᵥ x) = -x := by
  rw [Matrix.mulVec_mulVec, h.II, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pe,
    Matrix.vecMulVec_mulVec, hx]
  simp
theorem Idot (h : Dat M J e) (x z : V21) : (I M J *ᵥ x) ⬝ᵥ z = -(x ⬝ᵥ (I M J *ᵥ z)) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.It, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]
theorem Ie (h : Dat M J e) : I M J *ᵥ e = 0 := by
  rw [I, Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.sum_eq_zero, smul_zero]
  intro s _
  rw [← Matrix.mulVec_mulVec, h.ker, Matrix.mulVec_zero]
theorem eI (h : Dat M J e) (x : V21) : e ⬝ᵥ (I M J *ᵥ x) = 0 := by
  have := h.Idot e x
  rw [h.Ie, zero_dotProduct] at this; linarith

theorem expd (h : Dat M J e) (y : V10) : M y = ∑ s, y s • M (f s) := by
  have hz : ∀ (S : Finset (Fin 10)) (g : Fin 10 → V10), M (∑ s ∈ S, g s) = ∑ s ∈ S, M (g s) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp [h.zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]
  have h1 : y = ∑ s, y s • f s := by
    ext t; simp [f, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [hz]; exact Finset.sum_congr rfl fun s _ => h.smul _ _

theorem exists_pr (h : Dat M J e) : ∃ p r : V10, p ⬝ᵥ p = 1 ∧ r ⬝ᵥ r = 1 ∧ p ⬝ᵥ r = 0 ∧ jy J p ⬝ᵥ r = 0 := by
  have hr : ∃ r : V10, r ≠ 0 ∧ f 0 ⬝ᵥ r = 0 ∧ jy J (f 0) ⬝ᵥ r = 0 := by
    by_cases h1 : J 0 1 = 0
    · refine ⟨f 1, ?_, by rw [ff]; simp, by rw [jf, h1]⟩
      intro h0
      have := congrFun h0 1
      simp [f] at this
    · refine ⟨J 0 2 • f 1 - J 0 1 • f 2, ?_, ?_, ?_⟩
      · intro h0
        have := congrFun h0 2
        simp [f, Pi.single_apply] at this
        exact h1 this
      · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, ff, ff]; simp
      · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, jf, jf, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨r, h0, h1, h2⟩ := hr
  have hp : 0 < r ⬝ᵥ r := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun h => h0 (dotProduct_self_eq_zero.1 h.symm)
  have hq : √(r ⬝ᵥ r) * √(r ⬝ᵥ r) = r ⬝ᵥ r := Real.mul_self_sqrt hp.le
  have hq0 : √(r ⬝ᵥ r) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨f 0, (√(r ⬝ᵥ r))⁻¹ • r, by rw [ff]; simp, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nth_rw 3 [← hq]
    field_simp
  · rw [dotProduct_smul, h1, smul_zero]
  · rw [dotProduct_smul, h2, smul_zero]

theorem exists_om (h : Dat M J e) (p r : V10) (hp : p ⬝ᵥ p = 1) (hr : r ⬝ᵥ r = 1) (hpr : p ⬝ᵥ r = 0)
    (hjpr : jy J p ⬝ᵥ r = 0) : ∃ o : V21, o ⬝ᵥ o = 1 ∧ M p *ᵥ o = 0 ∧ M r *ᵥ o = 0 ∧ e ⬝ᵥ o = 0 := by
  have hrp : r ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact hpr
  have hjrp : jy J r ⬝ᵥ p = 0 := by rw [h.jip, dotProduct_comm, hjpr, neg_zero]
  have c1 : M r * M r * M p + M p * M r * M r = M p := by
    rw [h.L1, hr, hrp, hjrp]; simp
  have cp : M p * M p * M p = M p := by rw [h.cube, hp, one_smul]
  have cr : M r * M r * M r = M r := by rw [h.cube, hr, one_smul]
  have comm : (M p * M p) * (M r * M r) = (M r * M r) * (M p * M p) := by
    have a1 := congrArg (fun X => X * M p) c1
    have a2 := congrArg (fun X => M p * X) c1
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc] at a1 a2
    have a3 : M r * M r * M p * M p = M p * M p - M p * M r * M r * M p := eq_sub_of_add_eq a1
    have a4 : M p * M p * M r * M r = M p * M p - M p * M r * M r * M p := eq_sub_of_add_eq' a2
    simp only [← Matrix.mul_assoc]
    rw [a3, a4]
  let K : M21 := (1 - M p * M p) * (1 - M r * M r) - Pe e
  have hK : K.trace = 2 := by
    have : K = 1 - M p * M p - M r * M r + (M p * M p) * (M r * M r) - Pe e := by
      simp only [K]; noncomm_ring
    rw [this, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, h.tr4, h.tr, h.tr, h.trPe,
      hp, hr, hpr, hjpr, Matrix.trace_one]
    norm_num
  have hex : ∃ x : V21, K *ᵥ x ≠ 0 := by
    by_contra hc
    push_neg at hc
    have : K = 0 := by
      ext i j
      have := congrFun (hc (Pi.single j 1)) i
      simpa using this
    rw [this] at hK; simp at hK
  obtain ⟨x, hx⟩ := hex
  have k1 : M p * K = 0 := by
    have : M p * K = (M p - M p * M p * M p) * (1 - M r * M r) - M p * Pe e := by simp only [K]; noncomm_ring
    rw [this, cp, h.MPe]; simp
  have k2 : M r * K = 0 := by
    have : M r * K = (M r - M r * M r * M r) * (1 - M p * M p) - M r * Pe e +
        M r * ((M p * M p) * (M r * M r) - (M r * M r) * (M p * M p)) := by simp only [K]; noncomm_ring
    rw [this, cr, h.MPe, comm]; simp
  have k3 : Pe e * K = 0 := by
    have : Pe e * K = (Pe e - Pe e * M p * M p) * (1 - M r * M r) - Pe e * Pe e := by simp only [K]; noncomm_ring
    rw [this, h.PeM, h.PePe, Matrix.zero_mul, sub_zero, Matrix.mul_sub, ← Matrix.mul_assoc, h.PeM]; simp
  have hp' : 0 < (K *ᵥ x) ⬝ᵥ (K *ᵥ x) := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun h => hx (dotProduct_self_eq_zero.1 h.symm)
  have e0 : e ⬝ᵥ (K *ᵥ x) = 0 := by
    have : Pe e *ᵥ (K *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec, k3, Matrix.zero_mulVec]
    have h2 := congrArg (fun v => e ⬝ᵥ v) this
    simp only [Pe, Matrix.vecMulVec_mulVec, dotProduct_zero] at h2
    simpa [dotProduct_smul, h.ee] using h2
  have m1 : M p *ᵥ (K *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec, k1, Matrix.zero_mulVec]
  have m2 : M r *ᵥ (K *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec, k2, Matrix.zero_mulVec]
  generalize K *ᵥ x = w at *
  have hq : √(w ⬝ᵥ w) * √(w ⬝ᵥ w) = w ⬝ᵥ w := Real.mul_self_sqrt hp'.le
  have hq0 : √(w ⬝ᵥ w) ≠ 0 := (Real.sqrt_pos.2 hp').ne'
  refine ⟨(√(w ⬝ᵥ w))⁻¹ • w, ?_, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nth_rw 3 [← hq]
    field_simp
  · rw [Matrix.mulVec_smul, m1, smul_zero]
  · rw [Matrix.mulVec_smul, m2, smul_zero]
  · rw [dotProduct_smul, e0, smul_zero]

theorem sq_le (h : Dat M J e) (z : V10) (o : V21) : (M z *ᵥ o) ⬝ᵥ (M z *ᵥ o) ≤ (z ⬝ᵥ z) * (o ⬝ᵥ o) ∧
    ((M z *ᵥ o) ⬝ᵥ (M z *ᵥ o) = (z ⬝ᵥ z) * (o ⬝ᵥ o) → M z *ᵥ (M z *ᵥ o) = (z ⬝ᵥ z) • o) := by
  have c : M z *ᵥ (M z *ᵥ (M z *ᵥ o)) = (z ⬝ᵥ z) • (M z *ᵥ o) := by
    have := congrArg (fun X => X *ᵥ o) (h.cube z)
    simpa only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] using this
  have k : ((z ⬝ᵥ z) • o - M z *ᵥ (M z *ᵥ o)) ⬝ᵥ ((z ⬝ᵥ z) • o - M z *ᵥ (M z *ᵥ o)) =
      (z ⬝ᵥ z) * ((z ⬝ᵥ z) * (o ⬝ᵥ o) - (M z *ᵥ o) ⬝ᵥ (M z *ᵥ o)) := by
    have k1 : (M z *ᵥ (M z *ᵥ o)) ⬝ᵥ o = (M z *ᵥ o) ⬝ᵥ (M z *ᵥ o) := by rw [h.mdot]
    have k2 : o ⬝ᵥ (M z *ᵥ (M z *ᵥ o)) = (M z *ᵥ o) ⬝ᵥ (M z *ᵥ o) := by rw [h.mdot]
    have k3 : (M z *ᵥ (M z *ᵥ o)) ⬝ᵥ (M z *ᵥ (M z *ᵥ o)) = (z ⬝ᵥ z) * ((M z *ᵥ o) ⬝ᵥ (M z *ᵥ o)) := by
      rw [h.mdot, c, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, k1, k2, k3]
    ring
  have hz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hn : 0 ≤ ((z ⬝ᵥ z) • o - M z *ᵥ (M z *ᵥ o)) ⬝ᵥ ((z ⬝ᵥ z) • o - M z *ᵥ (M z *ᵥ o)) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  constructor
  · rcases hz.eq_or_lt with h0 | h0
    · have : z = 0 := dotProduct_self_eq_zero.1 h0.symm
      subst this; simp [h.zero]
    · rw [k] at hn
      have := nonneg_of_mul_nonneg_right hn h0
      linarith
  · intro he
    rw [he, sub_self, mul_zero] at k
    exact (sub_eq_zero.1 (dotProduct_self_eq_zero.1 k)).symm
end Dat

/-- frame: two complex orthonormal normal vectors p, r and a unit vector o killed by M p and M r -/
structure Fr (M : V10 → M21) (J : Matrix (Fin 10) (Fin 10) ℝ) (e : V21) (p r : V10) (o : V21) : Prop
    extends Dat M J e where
  pp : p ⬝ᵥ p = 1
  rr : r ⬝ᵥ r = 1
  pr : p ⬝ᵥ r = 0
  jpr : jy J p ⬝ᵥ r = 0
  oo : o ⬝ᵥ o = 1
  po : M p *ᵥ o = 0
  ro : M r *ᵥ o = 0
  eo : e ⬝ᵥ o = 0

/-- orthogonal to the complex span of p and r -/
structure Wp (J : Matrix (Fin 10) (Fin 10) ℝ) (p r b : V10) : Prop where
  a1 : p ⬝ᵥ b = 0
  a2 : jy J p ⬝ᵥ b = 0
  a3 : r ⬝ᵥ b = 0
  a4 : jy J r ⬝ᵥ b = 0

namespace Fr
variable {M : V10 → M21} {J : Matrix (Fin 10) (Fin 10) ℝ} {e : V21} {p r : V10} {o : V21}

theorem dec (h : Fr M J e p r o) (y : V10) : ∃ (y1 y2 y3 y4 : ℝ) (c : V10), Wp J p r c ∧
    y = y1 • p + y2 • jy J p + y3 • r + y4 • jy J r + c := by
  have d := h.toDat
  have h1 : p ⬝ᵥ jy J p = 0 := by rw [dotProduct_comm, d.jself]
  have h2 : r ⬝ᵥ jy J r = 0 := by rw [dotProduct_comm, d.jself]
  have h3 : p ⬝ᵥ jy J r = 0 := by have := d.jip p r; rw [h.jpr] at this; linarith
  have h4 : r ⬝ᵥ p = 0 := by rw [dotProduct_comm, h.pr]
  have h5 : r ⬝ᵥ jy J p = 0 := by rw [dotProduct_comm, h.jpr]
  have h6 : jy J r ⬝ᵥ p = 0 := by rw [dotProduct_comm, h3]
  refine ⟨p ⬝ᵥ y, jy J p ⬝ᵥ y, r ⬝ᵥ y, jy J r ⬝ᵥ y, y - ((p ⬝ᵥ y) • p + (jy J p ⬝ᵥ y) • jy J p +
    (r ⬝ᵥ y) • r + (jy J r ⬝ᵥ y) • jy J r), ⟨?_, ?_, ?_, ?_⟩, by abel⟩ <;>
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, d.jjip, d.jself, h.pp, h.rr, h.pr, h.jpr,
    h1, h2, h3, h4, h5, h6] <;> ring

theorem wj (h : Fr M J e p r o) {b : V10} (hb : Wp J p r b) : Wp J p r (jy J b) := by
  have d := h.toDat
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := d.jip p b; rw [hb.a2] at this; linarith
  · rw [d.jjip, hb.a1]
  · have := d.jip r b; rw [hb.a4] at this; linarith
  · rw [d.jjip, hb.a3]

/-- on the complement of p, r the operators act on o with full length -/
theorem wsq (h : Fr M J e p r o) {b : V10} (hb : Wp J p r b) : M b *ᵥ (M b *ᵥ o) = (b ⬝ᵥ b) • o := by
  have d := h.toDat
  refine (d.sq_le b o).2 ?_
  rw [h.oo, mul_one]
  let N : Matrix (Fin 21) (Fin 10) ℝ := Matrix.of fun i s => (M (Dat.f s) *ᵥ o) i
  have hN : ∀ x, N *ᵥ x = M x *ᵥ o := by
    intro x
    rw [d.expd x, Matrix.sum_mulVec]
    ext i
    simp [N, Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.smul_mulVec, mul_comm]
  let K : Matrix (Fin 10) (Fin 10) ℝ := 1 - N.transpose * N - Matrix.vecMulVec p p -
    Matrix.vecMulVec (jy J p) (jy J p) - Matrix.vecMulVec r r - Matrix.vecMulVec (jy J r) (jy J r)
  have hq : ∀ x, x ⬝ᵥ K *ᵥ x = x ⬝ᵥ x - (M x *ᵥ o) ⬝ᵥ (M x *ᵥ o) - (p ⬝ᵥ x) ^ 2 - (jy J p ⬝ᵥ x) ^ 2 -
      (r ⬝ᵥ x) ^ 2 - (jy J r ⬝ᵥ x) ^ 2 := by
    intro x
    have e1 : x ⬝ᵥ (N.transpose * N) *ᵥ x = (M x *ᵥ o) ⬝ᵥ (M x *ᵥ o) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hN]
    have e2 : ∀ v : V10, x ⬝ᵥ (Matrix.vecMulVec v v) *ᵥ x = (v ⬝ᵥ x) ^ 2 := by
      intro v
      rw [Matrix.vecMulVec_mulVec]
      simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm x v]; ring
    simp only [K, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, e1, e2]
  have hKs : K.transpose = K := by
    simp only [K, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one,
      Matrix.transpose_vecMulVec]
  have hnn : ∀ x, 0 ≤ x ⬝ᵥ K *ᵥ x := by
    intro x
    obtain ⟨x1, x2, x3, x4, c, hc, hx⟩ := h.dec x
    have hm : M x *ᵥ o = M c *ᵥ o := by
      rw [hx]
      simp only [d.add, d.smul, Matrix.add_mulVec, Matrix.smul_mulVec, d.vj, h.po, h.ro, Matrix.mulVec_zero,
        smul_zero, zero_add]
    have h1 : p ⬝ᵥ jy J p = 0 := by rw [dotProduct_comm, d.jself]
    have h2 : r ⬝ᵥ jy J r = 0 := by rw [dotProduct_comm, d.jself]
    have h3 : p ⬝ᵥ jy J r = 0 := by have := d.jip p r; rw [h.jpr] at this; linarith
    have h4 : r ⬝ᵥ p = 0 := by rw [dotProduct_comm, h.pr]
    have h5 : r ⬝ᵥ jy J p = 0 := by rw [dotProduct_comm, h.jpr]
    have h6 : jy J r ⬝ᵥ p = 0 := by rw [dotProduct_comm, h3]
    have g1 : c ⬝ᵥ p = 0 := by rw [dotProduct_comm, hc.a1]
    have g2 : c ⬝ᵥ jy J p = 0 := by rw [dotProduct_comm, hc.a2]
    have g3 : c ⬝ᵥ r = 0 := by rw [dotProduct_comm, hc.a3]
    have g4 : c ⬝ᵥ jy J r = 0 := by rw [dotProduct_comm, hc.a4]
    have hl := (d.sq_le c o).1
    rw [h.oo, mul_one] at hl
    rw [hq, hm, hx]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, d.jjip, d.jself, h.pp,
      h.rr, h.pr, h.jpr, h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, hc.a1, hc.a2, hc.a3, hc.a4]
    nlinarith
  have htr : K.trace = 0 := by
    have e1 : (N.transpose * N).trace = 6 := by
      have e2 : (N.transpose * N).trace = ∑ s, o ⬝ᵥ (M (Dat.f s) * M (Dat.f s)) *ᵥ o := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Matrix.mulVec_mulVec, ← d.mdot, Matrix.diag_apply, Matrix.mul_apply]
        rfl
      have e3 := d.OmE
      rw [Dat.Om] at e3
      rw [e2, ← dotProduct_sum, ← Matrix.sum_mulVec, e3, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Dat.Pe, Matrix.vecMulVec_mulVec, h.eo]
      simp [h.oo]
    simp only [K, Matrix.trace_sub, e1, Matrix.trace_vecMulVec, Matrix.trace_one, d.jjip, h.pp, h.rr]
    norm_num
  have hps : K.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hKs]
    · simpa using hnn x
  have hK0 : K = 0 := hps.trace_eq_zero_iff.1 htr
  have := hq b
  rw [hK0, hb.a1, hb.a2, hb.a3, hb.a4] at this
  simp at this
  linarith
end Fr

namespace Fr
variable {M : V10 → M21} {J : Matrix (Fin 10) (Fin 10) ℝ} {e : V21} {p r : V10} {o : V21}

theorem qform (h : Fr M J e p r o) {c b : V10} (hc : Wp J p r c) (hb : Wp J p r b) :
    M c *ᵥ (M b *ᵥ o) = (c ⬝ᵥ b) • o + (c ⬝ᵥ jy J b) • (Dat.I M J *ᵥ o) := by
  have d := h.toDat
  have pol : ∀ {c b : V10}, Wp J p r c → Wp J p r b →
      M c *ᵥ (M b *ᵥ o) + M b *ᵥ (M c *ᵥ o) = (2 * (c ⬝ᵥ b)) • o := by
    intro c b hc hb
    have hs : Wp J p r (c + b) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [dotProduct_add, hc.a1, hc.a2, hc.a3, hc.a4, hb.a1, hb.a2, hb.a3, hb.a4, add_zero]
    have e1 := h.wsq hs
    have e2 := h.wsq hc
    have e3 := h.wsq hb
    simp only [d.add, Matrix.add_mulVec, Matrix.mulVec_add, e2, e3, dotProduct_add, add_dotProduct,
      dotProduct_comm b c] at e1
    have : M c *ᵥ (M b *ᵥ o) + M b *ᵥ (M c *ᵥ o) = (c ⬝ᵥ c) • o + M b *ᵥ (M c *ᵥ o) +
        (M c *ᵥ (M b *ᵥ o) + (b ⬝ᵥ b) • o) - (c ⬝ᵥ c) • o - (b ⬝ᵥ b) • o := by abel
    rw [this, e1]; module
  have e1 := pol hc hb
  have e2 := pol hc (h.wj hb)
  rw [d.vj, d.vj, d.vMI] at e2
  have e3 := congrArg (fun x => Dat.I M J *ᵥ x) e2
  simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, d.vII _ (d.eM _ _), neg_neg] at e3
  have : M c *ᵥ (M b *ᵥ o) = (1/2:ℝ) • ((M c *ᵥ (M b *ᵥ o) + M b *ᵥ (M c *ᵥ o)) +
      (M c *ᵥ (M b *ᵥ o) + -(M b *ᵥ (M c *ᵥ o)))) := by module
  rw [this, e1, e3]; module

theorem rp (h : Fr M J e p r o) : r ⬝ᵥ p = 0 := by rw [dotProduct_comm, h.pr]
theorem jrp (h : Fr M J e p r o) : jy J r ⬝ᵥ p = 0 := by
  rw [h.toDat.jip, dotProduct_comm, h.jpr, neg_zero]
theorem Ip (h : Fr M J e p r o) : M p *ᵥ (Dat.I M J *ᵥ o) = 0 := by rw [h.toDat.vMI, h.po]; simp
theorem Ir (h : Fr M J e p r o) : M r *ᵥ (Dat.I M J *ᵥ o) = 0 := by rw [h.toDat.vMI, h.ro]; simp

theorem ppb (h : Fr M J e p r o) {b : V10} (hb : Wp J p r b) :
    M p *ᵥ (M p *ᵥ (M b *ᵥ o)) = M b *ᵥ o := by
  have := h.toDat.vL1 p b o
  rw [h.po, Matrix.mulVec_zero, Matrix.mulVec_zero, h.pp, hb.a1, hb.a2] at this
  simpa using this
theorem rrb (h : Fr M J e p r o) {b : V10} (hb : Wp J p r b) :
    M r *ᵥ (M r *ᵥ (M b *ᵥ o)) = M b *ᵥ o := by
  have := h.toDat.vL1 r b o
  rw [h.ro, Matrix.mulVec_zero, Matrix.mulVec_zero, h.rr, hb.a3, hb.a4] at this
  simpa using this
theorem rrpb (h : Fr M J e p r o) {b : V10} (hb : Wp J p r b) :
    M r *ᵥ (M r *ᵥ (M p *ᵥ (M b *ᵥ o))) = 0 := by
  have := h.toDat.vL1 r p (M b *ᵥ o)
  rw [h.rrb hb, h.rr, h.rp, h.jrp] at this
  simpa using this
theorem rrcpb (h : Fr M J e p r o) {b c : V10} (hc : Wp J p r c) (hb : Wp J p r b) :
    M r *ᵥ (M r *ᵥ (M c *ᵥ (M p *ᵥ (M b *ᵥ o)))) = M c *ᵥ (M p *ᵥ (M b *ᵥ o)) := by
  have := h.toDat.vL1 r c (M p *ᵥ (M b *ᵥ o))
  rw [h.rrpb hb, h.rr, hc.a3, hc.a4] at this
  simpa using this
theorem rpb (h : Fr M J e p r o) {b : V10} (hb : Wp J p r b) :
    M r *ᵥ (M p *ᵥ (M b *ᵥ o)) = 0 := by
  have := h.toDat.vL2 r p b o
  have e1 : b ⬝ᵥ p = 0 := by rw [dotProduct_comm, hb.a1]
  have e2 : jy J b ⬝ᵥ p = 0 := by rw [dotProduct_comm, (h.wj hb).a1]
  rw [h.ro, h.rp, h.jrp, e1, e2] at this
  simpa using this
theorem prcpb (h : Fr M J e p r o) {b c : V10} (hc : Wp J p r c) (hb : Wp J p r b) :
    M p *ᵥ (M r *ᵥ (M c *ᵥ (M p *ᵥ (M b *ᵥ o)))) = -(M c *ᵥ (M r *ᵥ (M b *ᵥ o))) := by
  have := h.toDat.vL2 p r c (M p *ᵥ (M b *ᵥ o))
  have e1 : c ⬝ᵥ r = 0 := by rw [dotProduct_comm, hc.a3]
  have e2 : jy J c ⬝ᵥ r = 0 := by rw [dotProduct_comm, (h.wj hc).a3]
  rw [h.ppb hb, h.pr, h.jpr, e1, e2] at this
  simp only [zero_smul, add_zero, sub_zero] at this
  exact eq_neg_of_add_eq_zero_left this

/-- multiplication by the conjugate complex coordinate of y along v -/
noncomputable def lam (M : V10 → M21) (J : Matrix (Fin 10) (Fin 10) ℝ) (v y : V10) (x : V21) : V21 :=
  (v ⬝ᵥ y) • x - (jy J v ⬝ᵥ y) • (Dat.I M J *ᵥ x)

noncomputable def phi (M : V10 → M21) (J : Matrix (Fin 10) (Fin 10) ℝ) (p r : V10) (o : V21) (a y : V10) : V21 :=
  lam M J p a (lam M J r y o) - lam M J r a (lam M J p y o)
  - lam M J p a (M r *ᵥ (M y *ᵥ o)) + lam M J r a (M p *ᵥ (M y *ᵥ o))
  - lam M J r y (M p *ᵥ (M a *ᵥ o)) + M r *ᵥ (M y *ᵥ (M p *ᵥ (M a *ᵥ o)))

/-- the normal form of phi -/
theorem phi_form (h : Fr M J e p r o) {b c : V10} (hb : Wp J p r b) (hc : Wp J p r c)
    (a1 a2 a3 a4 y1 y2 y3 y4 : ℝ) :
    phi M J p r o (a1 • p + a2 • jy J p + a3 • r + a4 • jy J r + b)
      (y1 • p + y2 • jy J p + y3 • r + y4 • jy J r + c) =
    (a1 * y3 - a2 * y4 - a3 * y1 + a4 * y2) • o + (a3 * y2 + a4 * y1 - a1 * y4 - a2 * y3) • (Dat.I M J *ᵥ o) +
    M r *ᵥ (M (y1 • b + y2 • jy J b - a1 • c - a2 • jy J c) *ᵥ o) +
    M p *ᵥ (M (a3 • c + a4 • jy J c - y3 • b - y4 • jy J b) *ᵥ o) +
    M r *ᵥ (M c *ᵥ (M p *ᵥ (M b *ᵥ o))) := by
  have d := h.toDat
  have h1 : p ⬝ᵥ jy J p = 0 := by rw [dotProduct_comm, d.jself]
  have h2 : r ⬝ᵥ jy J r = 0 := by rw [dotProduct_comm, d.jself]
  have h3 : p ⬝ᵥ jy J r = 0 := by have := d.jip p r; rw [h.jpr] at this; linarith
  have h5 : r ⬝ᵥ jy J p = 0 := by rw [dotProduct_comm, h.jpr]
  have mo : ∀ (x1 x2 x3 x4 : ℝ) (v : V10), M (x1 • p + x2 • jy J p + x3 • r + x4 • jy J r + v) *ᵥ o = M v *ᵥ o := by
    intro x1 x2 x3 x4 v
    simp only [d.add, d.smul, Matrix.add_mulVec, Matrix.smul_mulVec, d.vj, h.po, h.ro, Matrix.mulVec_zero,
      smul_zero, zero_add]
  simp only [phi, lam, mo]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, d.jjip, d.jself, h.pp, h.rr, h.pr, h.jpr, h.rp, h.jrp,
    h1, h2, h3, h5, hb.a1, hb.a2, hb.a3, hb.a4, hc.a1, hc.a2, hc.a3, hc.a4]
  simp only [d.add, d.sub, d.smul, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, d.vj, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, d.vMI, Matrix.mulVec_neg, h.ppb hb, h.rrpb hb, d.vII o h.eo,
    Matrix.mulVec_zero]
  module

theorem phi_norm (h : Fr M J e p r o) (a y : V10) : phi M J p r o a y ⬝ᵥ phi M J p r o a y =
    (a ⬝ᵥ a) * (y ⬝ᵥ y) - (a ⬝ᵥ y) ^ 2 - (jy J a ⬝ᵥ y) ^ 2 := by
  have d := h.toDat
  obtain ⟨a1, a2, a3, a4, b, hb, rfl⟩ := h.dec a
  obtain ⟨y1, y2, y3, y4, c, hc, rfl⟩ := h.dec y
  rw [h.phi_form hb hc]
  have hbj := h.wj hb
  have hcj := h.wj hc
  have hu : Wp J p r (y1 • b + y2 • jy J b - a1 • c - a2 • jy J c) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, hc.a1, hc.a2, hc.a3, hc.a4, hb.a1, hb.a2, hb.a3,
      hb.a4, hcj.a1, hcj.a2, hcj.a3, hcj.a4, hbj.a1, hbj.a2, hbj.a3, hbj.a4, smul_zero, add_zero, sub_zero]
  have hv : Wp J p r (a3 • c + a4 • jy J c - y3 • b - y4 • jy J b) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, hc.a1, hc.a2, hc.a3, hc.a4, hb.a1, hb.a2, hb.a3,
      hb.a4, hcj.a1, hcj.a2, hcj.a3, hcj.a4, hbj.a1, hbj.a2, hbj.a3, hbj.a4, smul_zero, add_zero, sub_zero]
  have hn1 : (y1 • b + y2 • jy J b - a1 • c - a2 • jy J c) ⬝ᵥ (y1 • b + y2 • jy J b - a1 • c - a2 • jy J c) =
      (y1 ^ 2 + y2 ^ 2) * (b ⬝ᵥ b) + (a1 ^ 2 + a2 ^ 2) * (c ⬝ᵥ c)
        - 2 * (y1 * a1 + y2 * a2) * (b ⬝ᵥ c) - 2 * (y2 * a1 - y1 * a2) * (jy J b ⬝ᵥ c) := by
    have e1 : b ⬝ᵥ jy J c = -(jy J b ⬝ᵥ c) := by rw [d.jip, neg_neg]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, add_dotProduct, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, d.jjip, d.jself, dotProduct_comm c b, dotProduct_comm c (jy J b), dotProduct_comm (jy J c) b,
      dotProduct_comm b (jy J b), dotProduct_comm c (jy J c), e1]
    ring
  have hn2 : (a3 • c + a4 • jy J c - y3 • b - y4 • jy J b) ⬝ᵥ (a3 • c + a4 • jy J c - y3 • b - y4 • jy J b) =
      (y3 ^ 2 + y4 ^ 2) * (b ⬝ᵥ b) + (a3 ^ 2 + a4 ^ 2) * (c ⬝ᵥ c)
        - 2 * (y3 * a3 + y4 * a4) * (b ⬝ᵥ c) - 2 * (y4 * a3 - y3 * a4) * (jy J b ⬝ᵥ c) := by
    have e1 : b ⬝ᵥ jy J c = -(jy J b ⬝ᵥ c) := by rw [d.jip, neg_neg]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, add_dotProduct, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, d.jjip, d.jself, dotProduct_comm c b, dotProduct_comm c (jy J b), dotProduct_comm (jy J c) b,
      dotProduct_comm b (jy J b), dotProduct_comm c (jy J c), e1]
    ring
  generalize y1 • b + y2 • jy J b - a1 • c - a2 • jy J c = u at *
  generalize a3 • c + a4 • jy J c - y3 • b - y4 • jy J b = v at *
  -- inner products of the five pieces
  have nrm : ∀ {w : V10}, Wp J p r w → (M w *ᵥ o) ⬝ᵥ (M w *ᵥ o) = w ⬝ᵥ w := by
    intro w hw; rw [d.mdot, h.wsq hw, dotProduct_smul, h.oo, smul_eq_mul, mul_one]
  have i1 : o ⬝ᵥ (Dat.I M J *ᵥ o) = 0 := by have := d.Idot o o; rw [dotProduct_comm] at this; linarith
  have i2 : (Dat.I M J *ᵥ o) ⬝ᵥ (Dat.I M J *ᵥ o) = 1 := by rw [d.Idot, d.vII o h.eo, dotProduct_neg, neg_neg, h.oo]
  have oR : ∀ x, o ⬝ᵥ (M r *ᵥ x) = 0 := fun x => by rw [← d.mdot, h.ro, zero_dotProduct]
  have oP : ∀ x, o ⬝ᵥ (M p *ᵥ x) = 0 := fun x => by rw [← d.mdot, h.po, zero_dotProduct]
  have IR : ∀ x, (Dat.I M J *ᵥ o) ⬝ᵥ (M r *ᵥ x) = 0 := fun x => by rw [← d.mdot, h.Ir, zero_dotProduct]
  have IP : ∀ x, (Dat.I M J *ᵥ o) ⬝ᵥ (M p *ᵥ x) = 0 := fun x => by rw [← d.mdot, h.Ip, zero_dotProduct]
  have RR : (M r *ᵥ (M u *ᵥ o)) ⬝ᵥ (M r *ᵥ (M u *ᵥ o)) = u ⬝ᵥ u := by rw [d.mdot, h.rrb hu, nrm hu]
  have PP : (M p *ᵥ (M v *ᵥ o)) ⬝ᵥ (M p *ᵥ (M v *ᵥ o)) = v ⬝ᵥ v := by rw [d.mdot, h.ppb hv, nrm hv]
  have RP : (M r *ᵥ (M u *ᵥ o)) ⬝ᵥ (M p *ᵥ (M v *ᵥ o)) = 0 := by rw [d.mdot, h.rpb hv, dotProduct_zero]
  have RX : (M r *ᵥ (M u *ᵥ o)) ⬝ᵥ (M r *ᵥ (M c *ᵥ (M p *ᵥ (M b *ᵥ o)))) = 0 := by
    rw [d.mdot, h.rrcpb hc hb, ← d.mdot, h.qform hc hu, add_dotProduct, smul_dotProduct, smul_dotProduct, oP, IP]
    simp
  have PX : (M p *ᵥ (M v *ᵥ o)) ⬝ᵥ (M r *ᵥ (M c *ᵥ (M p *ᵥ (M b *ᵥ o)))) = 0 := by
    rw [d.mdot, h.prcpb hc hb, dotProduct_neg, ← d.mdot, h.qform hc hv, add_dotProduct, smul_dotProduct,
      smul_dotProduct, oR, IR]
    simp
  have XX : (M r *ᵥ (M c *ᵥ (M p *ᵥ (M b *ᵥ o)))) ⬝ᵥ (M r *ᵥ (M c *ᵥ (M p *ᵥ (M b *ᵥ o)))) =
      (c ⬝ᵥ c) * (b ⬝ᵥ b) - (b ⬝ᵥ c) ^ 2 - (jy J b ⬝ᵥ c) ^ 2 := by
    have e1 : M c *ᵥ (M c *ᵥ (M p *ᵥ (M b *ᵥ o))) =
        (c ⬝ᵥ c) • (M p *ᵥ (M b *ᵥ o)) - M p *ᵥ (M c *ᵥ (M c *ᵥ (M b *ᵥ o))) := by
      have := d.vL1 c p (M b *ᵥ o)
      have e1 : c ⬝ᵥ p = 0 := by rw [dotProduct_comm, hc.a1]
      have e2 : jy J c ⬝ᵥ p = 0 := by rw [dotProduct_comm, hcj.a1]
      rw [e1, e2, zero_smul, zero_smul, add_zero, add_zero] at this
      exact eq_sub_of_add_eq this
    have e2 : (M p *ᵥ (M b *ᵥ o)) ⬝ᵥ (M p *ᵥ (M b *ᵥ o)) = b ⬝ᵥ b := by rw [d.mdot, h.ppb hb, nrm hb]
    have e3 : (M p *ᵥ (M b *ᵥ o)) ⬝ᵥ (M p *ᵥ (M c *ᵥ (M c *ᵥ (M b *ᵥ o)))) =
        (M c *ᵥ (M b *ᵥ o)) ⬝ᵥ (M c *ᵥ (M b *ᵥ o)) := by
      rw [← d.mdot p, h.ppb hb, ← d.mdot c]
    rw [d.mdot, h.rrcpb hc hb, d.mdot, e1, dotProduct_sub, dotProduct_smul, e2, e3, h.qform hc hb]
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, h.oo, i1, i2,
      dotProduct_comm (Dat.I M J *ᵥ o) o, dotProduct_comm c b, dotProduct_comm c (jy J b)]
    ring
  have h1 : p ⬝ᵥ jy J p = 0 := by rw [dotProduct_comm, d.jself]
  have h2 : r ⬝ᵥ jy J r = 0 := by rw [dotProduct_comm, d.jself]
  have h3 : p ⬝ᵥ jy J r = 0 := by have := d.jip p r; rw [h.jpr] at this; linarith
  have h5 : r ⬝ᵥ jy J p = 0 := by rw [dotProduct_comm, h.jpr]
  have cc : ∀ {w : V10}, Wp J p r w → w ⬝ᵥ p = 0 ∧ w ⬝ᵥ jy J p = 0 ∧ w ⬝ᵥ r = 0 ∧ w ⬝ᵥ jy J r = 0 := by
    intro w hw
    exact ⟨by rw [dotProduct_comm, hw.a1], by rw [dotProduct_comm, hw.a2], by rw [dotProduct_comm, hw.a3],
      by rw [dotProduct_comm, hw.a4]⟩
  obtain ⟨b1, b2, b3, b4⟩ := cc hb
  obtain ⟨c1, c2, c3, c4⟩ := cc hc
  obtain ⟨d1, d2, d3, d4⟩ := cc hbj
  -- left side
  generalize hR : M r *ᵥ (M u *ᵥ o) = R at *
  generalize hP : M p *ᵥ (M v *ᵥ o) = P at *
  have oX := oR (M c *ᵥ (M p *ᵥ (M b *ᵥ o)))
  have IX := IR (M c *ᵥ (M p *ᵥ (M b *ᵥ o)))
  have oR' : o ⬝ᵥ R = 0 := by rw [← hR]; exact oR _
  have IR' : (Dat.I M J *ᵥ o) ⬝ᵥ R = 0 := by rw [← hR]; exact IR _
  have oP' : o ⬝ᵥ P = 0 := by rw [← hP]; exact oP _
  have IP' : (Dat.I M J *ᵥ o) ⬝ᵥ P = 0 := by rw [← hP]; exact IP _
  generalize M r *ᵥ (M c *ᵥ (M p *ᵥ (M b *ᵥ o))) = X at *
  generalize Dat.I M J *ᵥ o = o' at *
  simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, h.oo, i1, i2, oX, IX, oR',
    IR', oP', IP', RR, PP, RP, RX, PX, XX, dotProduct_comm o' o, dotProduct_comm R o, dotProduct_comm P o,
    dotProduct_comm X o, dotProduct_comm R o', dotProduct_comm P o', dotProduct_comm X o', dotProduct_comm P R,
    dotProduct_comm X R, dotProduct_comm X P, hn1, hn2, Dat.j_add, Dat.j_smul, d.jjy, neg_dotProduct,
    d.jjip, d.jself, h.pp, h.rr, h.pr, h.jpr, h.rp, h.jrp, h1, h2, h3, h5, hb.a1, hb.a2, hb.a3, hb.a4, hc.a1, hc.a2,
    hc.a3, hc.a4, b1, b2, b3, b4, c1, c2, c3, c4, d1, d2, d3, d4]
  ring

theorem Mphi (h : Fr M J e p r o) (a y : V10) : M y *ᵥ phi M J p r o a y = 0 := by
  have d := h.toDat
  have s1 : y ⬝ᵥ r = r ⬝ᵥ y := dotProduct_comm _ _
  have s2 : jy J y ⬝ᵥ r = -(jy J r ⬝ᵥ y) := by rw [d.jip, dotProduct_comm]
  have s3 : y ⬝ᵥ p = p ⬝ᵥ y := dotProduct_comm _ _
  have s4 : jy J y ⬝ᵥ p = -(jy J p ⬝ᵥ y) := by rw [d.jip, dotProduct_comm]
  simp only [phi, lam, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, d.vMI, d.vR, s1, s2, s3, s4,
    Matrix.mulVec_neg, d.vII _ (d.eM _ _)]
  module

theorem phi_skew (h : Fr M J e p r o) (a y : V10) : phi M J p r o a y = -phi M J p r o y a := by
  have d := h.toDat
  have k := congrArg (fun x => M r *ᵥ x) (d.vL2 y p a o)
  have s2 : jy J y ⬝ᵥ p = -(jy J p ⬝ᵥ y) := by rw [d.jip, dotProduct_comm]
  have s4 : jy J a ⬝ᵥ p = -(jy J p ⬝ᵥ a) := by rw [d.jip, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, s2, s4, dotProduct_comm y p,
    dotProduct_comm a p, d.vj, d.vMI] at k
  have k' := eq_sub_of_add_eq k
  simp only [phi, lam, Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [k']
  module

theorem phi_e (h : Fr M J e p r o) (a y : V10) : e ⬝ᵥ phi M J p r o a y = 0 := by
  have d := h.toDat
  simp only [phi, lam, dotProduct_add, dotProduct_sub, dotProduct_smul, d.eM, d.eI, h.eo, Matrix.mulVec_sub,
    Matrix.mulVec_smul, smul_zero, sub_zero, add_zero]

theorem phi_add (h : Fr M J e p r o) (a y z : V10) : phi M J p r o a (y + z) =
    phi M J p r o a y + phi M J p r o a z := by
  simp only [phi, lam, h.toDat.add, dotProduct_add, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul]
  module
theorem phi_smul (h : Fr M J e p r o) (a y : V10) (t : ℝ) : phi M J p r o a (t • y) =
    t • phi M J p r o a y := by
  simp only [phi, lam, h.toDat.smul, dotProduct_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub,
    smul_eq_mul]
  module
end Fr

/-- a skew bilinear family with M(y) u(a,y) = 0 and the Gram norm gives the square relation -/
theorem final {M : V10 → M21} {J : Matrix (Fin 10) (Fin 10) ℝ} {e : V21} (d : Dat M J e) (u : V10 → V10 → V21)
    (ha : ∀ a y z, u a (y + z) = u a y + u a z) (hs : ∀ a y (t : ℝ), u a (t • y) = t • u a y)
    (hk : ∀ a y, u a y = -u y a) (hM : ∀ a y, M y *ᵥ u a y = 0)
    (hn : ∀ a y, u a y ⬝ᵥ u a y = (a ⬝ᵥ a) * (y ⬝ᵥ y) - (a ⬝ᵥ y) ^ 2) (w : V10) :
    M w * M w + ∑ a, Matrix.vecMulVec (u (Dat.f a) w) (u (Dat.f a) w) = (w ⬝ᵥ w) • (1 : M21) := by
  have hz : ∀ a, u a 0 = 0 := by intro a; simpa using hs a 0 0
  have hsum : ∀ a (S : Finset (Fin 10)) (g : Fin 10 → V10), u a (∑ s ∈ S, g s) = ∑ s ∈ S, u a (g s) := by
    intro a S g
    induction S using Finset.induction_on with
    | empty => simp [hz]
    | insert b S hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ha, ih]
  have hex : ∀ y : V10, y = ∑ s, y s • Dat.f s := by
    intro y; ext t; simp [Dat.f, Finset.sum_apply, Pi.single_apply]
  let U : Matrix (Fin 21) (Fin 10) ℝ := Matrix.of fun i a => u (Dat.f a) w i
  have hU : ∀ x, U *ᵥ x = u x w := by
    intro x
    rw [hk x w]
    conv_rhs => rw [hex x]
    rw [hsum]
    ext i
    simp only [U, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.neg_apply, Finset.sum_apply, hs, Pi.smul_apply,
      smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hk (Dat.f s) w, Pi.neg_apply]; ring
  have hW : ∑ a, Matrix.vecMulVec (u (Dat.f a) w) (u (Dat.f a) w) = U * U.transpose := by
    ext i j
    simp [U, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
  have hG : U.transpose * U = (w ⬝ᵥ w) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - Matrix.vecMulVec w w := by
    rw [← sub_eq_zero]
    refine sym_zero _ ?_ fun x => ?_
    · simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.transpose_vecMulVec]
    · have e1 : x ⬝ᵥ (U.transpose * U) *ᵥ x = u x w ⬝ᵥ u x w := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hU]
      simp only [Matrix.sub_mulVec, dotProduct_sub, e1, hn, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        Matrix.vecMulVec_mulVec, smul_eq_mul, op_smul_eq_smul]
      rw [dotProduct_comm w x]; ring
  have hMU : M w * U = 0 := by
    ext i a
    have := congrFun (hM (Dat.f a) w) i
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have huw : U *ᵥ w = 0 := by
    rw [hU]
    have := hk w w
    exact self_eq_neg.1 this
  rw [hW]
  set c := w ⬝ᵥ w with hc
  set W := U * U.transpose with hWd
  have hWt : W.transpose = W := by rw [hWd, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMW : M w * W = 0 := by rw [hWd, ← Matrix.mul_assoc, hMU, Matrix.zero_mul]
  have hWM : W * M w = 0 := by
    have := congrArg Matrix.transpose hMW
    rwa [Matrix.transpose_mul, hWt, d.sym, Matrix.transpose_zero] at this
  have hWW : W * W = c • W := by
    have : W * W = U * (U.transpose * U) * U.transpose := by rw [hWd]; simp only [Matrix.mul_assoc]
    rw [this, hG, Matrix.mul_sub, Matrix.mul_vecMulVec, huw, Matrix.zero_vecMulVec, sub_zero, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
  have hcube := d.cube w
  have hq : M w * M w * M w * M w = c • (M w * M w) := by rw [hcube, Matrix.smul_mul]
  have htW : W.trace = 9 * c := by
    rw [hWd, Matrix.trace_mul_comm, hG, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_vecMulVec]
    simp only [Fintype.card_fin, smul_eq_mul, ← hc]; push_cast; ring
  have key : c • (1 : M21) - M w * M w - W = 0 := by
    refine tr_sq_zero _ ?_ ?_
    · rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, d.sym, hWt,
        Matrix.transpose_one]
    · have e1 : (c • (1 : M21) - M w * M w - W) * (c • (1 : M21) - M w * M w - W) =
          (c * c) • (1 : M21) - (2 * c) • (M w * M w) - (2 * c) • W + M w * M w * M w * M w + M w * (M w * W) +
            (W * M w) * M w + W * W := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]
        module
      rw [e1, hq, hMW, hWM, hWW]
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, d.tr, htW, Matrix.trace_one, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.trace_zero, Fintype.card_fin, smul_eq_mul, ← hc]
      push_cast; ring
  have := sub_eq_zero.1 key
  rw [← this]; abel

theorem h2 (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ) (e : Fin 21 → ℝ)
    (hA : ∀ s, (A s).transpose = A s)
    (htr : ∀ y : Fin 10 → ℝ, ((∑ s, y s • A s) * (∑ s, y s • A s)).trace = 12 * ∑ s, y s * y s)
    (he : ∑ i, e i * e i = 1) (hAe : ∀ s, A s *ᵥ e = 0) (hJ : J.transpose = -J) (hJJ : J * J = -1)
    (hR : ∀ y z : Fin 10 → ℝ, (∑ s, y s • A s) * (∑ s, z s • A s) * (∑ s, y s • A s) =
      (∑ s, y s * z s) • (∑ s, y s • A s) - (∑ s, (y ᵥ* J) s * z s) • ∑ s, (y ᵥ* J) s • A s) :
    ∃ u : Fin 10 → Fin 10 → Fin 21 → ℝ, (∀ a s t, A s *ᵥ u a t + A t *ᵥ u a s = 0) ∧ (∀ a s, u a s = -u s a) ∧
    ∀ w : Fin 10 → ℝ, (∑ s, w s • A s) * (∑ s, w s • A s) +
      ∑ a, Matrix.vecMulVec (∑ s, w s • u a s) (∑ s, w s • u a s) =
      (∑ s, w s * w s) • (1 : Matrix (Fin 21) (Fin 21) ℝ) := by
  let M : V10 → M21 := fun y => ∑ s, y s • A s
  have d : Dat M J e :=
    { add := fun y z => by simp only [M, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      smul := fun c y => by simp only [M, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      sym := fun y => by
        simp only [M, Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, hA]
      tr := htr
      ee := he
      ker := fun y => by
        simp only [M, Matrix.sum_mulVec]
        exact Finset.sum_eq_zero fun s _ => by rw [Matrix.smul_mulVec, hAe, smul_zero]
      hJ := hJ
      hJJ := hJJ
      R := hR }
  obtain ⟨p, r, hp, hr, hpr, hj⟩ := d.exists_pr
  obtain ⟨o, h1, h2, h3, h4⟩ := d.exists_om p r hp hr hpr hj
  have h : Fr M J e p r o := { toDat := d, pp := hp, rr := hr, pr := hpr, jpr := hj, oo := h1, po := h2, ro := h3, eo := h4 }
  let u : V10 → V10 → V21 := fun a y => Fr.phi M J p r o a y + (jy J a ⬝ᵥ y) • e
  have ha : ∀ a y z, u a (y + z) = u a y + u a z := by
    intro a y z; simp only [u, h.phi_add, dotProduct_add, add_smul]; abel
  have hs : ∀ a y (t : ℝ), u a (t • y) = t • u a y := by
    intro a y t; simp only [u, h.phi_smul, dotProduct_smul, smul_eq_mul, smul_add, mul_smul]
  have hk : ∀ a y, u a y = -u y a := by
    intro a y
    have e1 : jy J a ⬝ᵥ y = -(jy J y ⬝ᵥ a) := by rw [d.jip, dotProduct_comm]
    simp only [u]
    rw [h.phi_skew a y, e1]; module
  have hM : ∀ a y, M y *ᵥ u a y = 0 := by
    intro a y; simp only [u]
    rw [Matrix.mulVec_add, h.Mphi, Matrix.mulVec_smul, d.ker, smul_zero, add_zero]
  have hn : ∀ a y, u a y ⬝ᵥ u a y = (a ⬝ᵥ a) * (y ⬝ᵥ y) - (a ⬝ᵥ y) ^ 2 := by
    intro a y; simp only [u]
    have e2 : Fr.phi M J p r o a y ⬝ᵥ e = 0 := by rw [dotProduct_comm, h.phi_e]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, h.phi_norm, h.phi_e, e2, d.ee,
      smul_eq_mul]
    ring
  clear_value u
  have fin := final d u ha hs hk hM hn
  have hMf : ∀ s, M (Dat.f s) = A s := by
    intro s
    simp only [M, Dat.f]
    rw [Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
  have hz : ∀ a, u a 0 = 0 := by intro a; simpa using hs a 0 0
  have hsum : ∀ a (w : V10), ∑ s, w s • u a (Dat.f s) = u a w := by
    intro a w
    have key : ∀ (S : Finset (Fin 10)) (g : Fin 10 → V10), u a (∑ s ∈ S, g s) = ∑ s ∈ S, u a (g s) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp [hz]
      | insert b S hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ha, ih]
    have hex : w = ∑ s, w s • Dat.f s := by
      ext t; simp [Dat.f, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hex]
    rw [key]
    exact Finset.sum_congr rfl fun s _ => (hs _ _ _).symm
  refine ⟨fun a s => u (Dat.f a) (Dat.f s), fun a s t => ?_, fun a s => hk _ _, fun w => ?_⟩
  · have e1 := hM (Dat.f a) (Dat.f s + Dat.f t)
    rw [ha, d.add, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, hM, hM, hMf, hMf, zero_add, add_zero] at e1
    exact e1
  · simp only [hsum]
    exact fin w


end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1.H2 :=
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2.h2

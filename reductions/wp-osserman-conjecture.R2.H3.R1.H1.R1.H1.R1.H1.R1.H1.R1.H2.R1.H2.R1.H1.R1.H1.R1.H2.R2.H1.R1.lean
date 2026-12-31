import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-
Existence of the Clifford family in type (21, 10), split into geometry and algebra.
* H1 (geometry): the ten shape operators A_s have a common unit kernel vector e, and there is a complex
  structure J on the normal space with q_a(x) = <e,x> p_(J a)(x).
* H2 (algebra): a family of symmetric matrices with common kernel vector e and with
  M(y) M(z) M(y) = <y,z> M(y) - <Jy,z> M(Jy) is the tangent part of a Clifford system.
Proved here: the Ozeki-Takeuchi equations and the conclusion of H1 imply the relation used in H2.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1

open scoped BigOperators Matrix

/-- The Ozeki-Takeuchi data of type (21, 10) have a common unit kernel vector e of all shape
operators, and q_a(x) = <e,x> p_(J a)(x) for a complex structure J on the normal space. -/
def H1 : Prop :=
 ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
  (v : Fin 10 → Fin 10 → Fin 21 → ℝ),
 let p s (x : Fin 21 → ℝ) := ∑ i, ∑ j, A s i j * x i * x j
 let q a (x : Fin 21 → ℝ) := ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k
 let g (y : Fin 10 → ℝ) (x : Fin 21 → ℝ) i := ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)
 let M (y : Fin 10 → ℝ) := ∑ s, y s • A s
 let dy (u w : Fin 10 → ℝ) := ∑ s, u s * w s
 let dp (u w : Fin 21 → ℝ) := ∑ i, u i * w i
 (∀ s, (A s).transpose = A s) → (∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j) →
 (∀ y, M y * M y * M y = dy y y • M y) → (∀ s, (A s).trace = 0) → (∀ y, (M y * M y).trace = 12 * dy y y) →
 (∀ y x, dp (M y *ᵥ x) (g y x) = 0) →
 (∀ y x, dp ((M y * M y) *ᵥ x) (g y x) = 2 * dy y y * ∑ a, y a * q a x) →
 (∀ y x, (∑ s, y s * p s x) ^ 2 + (∑ i, g y x i ^ 2) + 3 * dy y y * (∑ s, p s x ^ 2) -
  4 * (∑ s, p s x * dp (A s *ᵥ x) ((M y * M y) *ᵥ x)) - 4 * dp x x * (∑ i, (M y *ᵥ x) i ^ 2) +
  4 * (∑ s, dp (A s *ᵥ x) (M y *ᵥ x) ^ 2) = 0) →
 (∀ x, ∑ s, p s x * q s x = 0) →
 (∀ x, (∑ s, q s x ^ 2) + (∑ i, (∑ s, p s x * (A s *ᵥ x) i) ^ 2) = dp x x * ∑ s, p s x ^ 2) →
 (∀ a x, q a x = ∑ s, dp (v a s) x * p s x) → (∀ a s t, A s *ᵥ v a t + A t *ᵥ v a s = 0) →
 ∃ (e : Fin 21 → ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ), dp e e = 1 ∧ (∀ s, A s *ᵥ e = 0) ∧
  J.transpose = -J ∧ J * J = -1 ∧ ∀ a x, q a x = dp e x * ∑ s, J a s * p s x

/-- Symmetric matrices A_s with common kernel vector e and the triple relation of the operators
exterior multiplication on the second exterior power of complex five-space carry a Clifford family. -/
def H2 : Prop :=
 ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ) (e : Fin 21 → ℝ),
 let M (y : Fin 10 → ℝ) := ∑ s, y s • A s
 (∀ s, (A s).transpose = A s) → (∀ y, (M y * M y).trace = 12 * ∑ s, y s * y s) →
 ∑ i, e i * e i = 1 → (∀ s, A s *ᵥ e = 0) → J.transpose = -J → J * J = -1 →
 (∀ y z, M y * M z * M y = (∑ s, y s * z s) • M y - (∑ s, (y ᵥ* J) s * z s) • M (y ᵥ* J)) →
 ∃ u : Fin 10 → Fin 10 → Fin 21 → ℝ, (∀ a s t, A s *ᵥ u a t + A t *ᵥ u a s = 0) ∧ (∀ a s, u a s = -u s a) ∧
  ∀ w : Fin 10 → ℝ, M w * M w + ∑ a, Matrix.vecMulVec (∑ s, w s • u a s) (∑ s, w s • u a s) =
   (∑ s, w s * w s) • (1 : Matrix (Fin 21) (Fin 21) ℝ)

section
variable {n : Type} [Fintype n] [DecidableEq n]

/-- a symmetric matrix with zero quadratic form is zero -/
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

theorem mv_sym {S : Matrix n n ℝ} (hS : S.transpose = S) (x y : n → ℝ) :
    (S *ᵥ x) ⬝ᵥ y = x ⬝ᵥ S *ᵥ y := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]
end

theorem gradient (q : Fin 21 → Fin 21 → Fin 21 → ℝ) (K : Matrix (Fin 21) (Fin 21) ℝ) (e : Fin 21 → ℝ)
    (hq : ∀ i j k, q i j k = q j i k ∧ q i j k = q i k j) (hK : K.transpose = K)
    (h : ∀ x : Fin 21 → ℝ, ∑ i, ∑ j, ∑ k, q i j k * x i * x j * x k = (e ⬝ᵥ x) * (x ⬝ᵥ K *ᵥ x))
    (x d : Fin 21 → ℝ) : (∑ i, d i * (3 * ∑ j, ∑ k, q i j k * x j * x k)) =
      (e ⬝ᵥ d) * (x ⬝ᵥ K *ᵥ x) + 2 * (e ⬝ᵥ x) * (d ⬝ᵥ K *ᵥ x) := by
  have e1 : ∀ a b c : Fin 21 → ℝ, ∑ i, ∑ j, ∑ k, q i j k * a i * b j * c k =
      ∑ i, ∑ j, ∑ k, q i j k * b i * a j * c k := by
    intro a b c
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(hq j i k).1]; ring
  have e2 : ∀ a b c : Fin 21 → ℝ, ∑ i, ∑ j, ∑ k, q i j k * a i * b j * c k =
      ∑ i, ∑ j, ∑ k, q i j k * a i * c j * b k := by
    intro a b c
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(hq i k j).2]; ring
  have h1 := h (x + d)
  have h2 := h (x - d)
  have h3 := h d
  have hs : x ⬝ᵥ K *ᵥ d = d ⬝ᵥ K *ᵥ x := by rw [← mv_sym hK, dotProduct_comm]
  simp only [Pi.add_apply, Pi.sub_apply, mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, hs] at h1 h2
  have e3 : (∑ i, d i * (3 * ∑ j, ∑ k, q i j k * x j * x k)) =
      3 * ∑ i, ∑ j, ∑ k, q i j k * d i * x j * x k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e3]
  have f1 := e1 x d x
  have f2 := e2 x x d
  have f3 := e1 d x d
  have f4 := e2 d d x
  linarith

theorem relR (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (J : Matrix (Fin 10) (Fin 10) ℝ) (e : Fin 21 → ℝ)
    (hA : ∀ s, (A s).transpose = A s)
    (hQ : ∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j)
    (h3 : ∀ y : Fin 10 → ℝ, (∑ s, y s • A s) * (∑ s, y s • A s) * (∑ s, y s • A s) =
      (∑ s, y s * y s) • ∑ s, y s • A s)
    (g1 : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ), ∑ i, ((∑ s, y s • A s) *ᵥ x) i *
      (∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) = 0)
    (g2 : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ), ∑ i, (((∑ s, y s • A s) * (∑ s, y s • A s)) *ᵥ x) i *
      (∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) =
      2 * (∑ s, y s * y s) * ∑ a, y a * ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k)
    (g4 : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ), (∑ s, y s * ∑ i, ∑ j, A s i j * x i * x j) ^ 2 +
      (∑ i, (∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) ^ 2) +
      3 * (∑ s, y s * y s) * (∑ s, (∑ i, ∑ j, A s i j * x i * x j) ^ 2) -
      4 * (∑ s, (∑ i, ∑ j, A s i j * x i * x j) *
        ∑ i, (A s *ᵥ x) i * (((∑ s, y s • A s) * (∑ s, y s • A s)) *ᵥ x) i) -
      4 * (∑ i, x i * x i) * (∑ i, ((∑ s, y s • A s) *ᵥ x) i ^ 2) +
      4 * (∑ s, (∑ i, (A s *ᵥ x) i * ((∑ s, y s • A s) *ᵥ x) i) ^ 2) = 0)
    (he : ∑ i, e i * e i = 1) (hAe : ∀ s, A s *ᵥ e = 0) (hJ : J.transpose = -J) (hJJ : J * J = -1)
    (hq : ∀ a (x : Fin 21 → ℝ), ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k =
      (∑ i, e i * x i) * ∑ s, J a s * ∑ i, ∑ j, A s i j * x i * x j) :
    ∀ y z : Fin 10 → ℝ, (∑ s, y s • A s) * (∑ s, z s • A s) * (∑ s, y s • A s) =
      (∑ s, y s * z s) • (∑ s, y s • A s) - (∑ s, (y ᵥ* J) s * z s) • ∑ s, (y ᵥ* J) s • A s := by
  -- abbreviation M(y)
  obtain ⟨M, hM⟩ : ∃ M : (Fin 10 → ℝ) → Matrix (Fin 21) (Fin 21) ℝ, ∀ y, M y = ∑ s, y s • A s :=
    ⟨_, fun _ => rfl⟩
  have hMs : ∀ y, (M y).transpose = M y := by
    intro y; rw [hM, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, hA]
  have hMe : ∀ y, M y *ᵥ e = 0 := by
    intro y; rw [hM, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun s _ => by rw [Matrix.smul_mulVec, hAe, smul_zero]
  have hadd : ∀ y z, M (y + z) = M y + M z := by
    intro y z; simp only [hM, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hsub : ∀ y z, M (y - z) = M y - M z := by
    intro y z; simp only [hM, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hsm : ∀ (c : ℝ) y, M (c • y) = c • M y := by
    intro c y; simp only [hM, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have pp : ∀ s (x : Fin 21 → ℝ), ∑ i, ∑ j, A s i j * x i * x j = x ⬝ᵥ A s *ᵥ x := by
    intro s x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have pM : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ), ∑ s, y s * (x ⬝ᵥ A s *ᵥ x) = x ⬝ᵥ M y *ᵥ x := by
    intro y x
    rw [hM, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [pp] at g4 hq
  simp only [← hM] at h3 g1 g2 g4 ⊢
  have cube : ∀ y, M y * M y * M y = (y ⬝ᵥ y) • M y := h3
  -- polarized cube
  have pol : ∀ y z, M y * M y * M z + M y * M z * M y + M z * M y * M y =
      (y ⬝ᵥ y) • M z + (2 * (y ⬝ᵥ z)) • M y := by
    intro y z
    have c1 := cube (y + z)
    have c2 := cube (y - z)
    have c3 := cube z
    have c4 : z ⬝ᵥ y = y ⬝ᵥ z := dotProduct_comm _ _
    rw [hadd] at c1
    rw [hsub] at c2
    simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, c4] at c1 c2
    have c5 : (2:ℝ) • (M y * M y * M z + M y * M z * M y + M z * M y * M y) =
        (M y + M z) * (M y + M z) * (M y + M z) - (M y - M z) * (M y - M z) * (M y - M z)
          - (2:ℝ) • (M z * M z * M z) := by
      simp only [two_smul]; noncomm_ring
    rw [c1, c2, c3] at c5
    have c6 : (M y * M y * M z + M y * M z * M y + M z * M y * M y) =
        (1/2 : ℝ) • ((2:ℝ) • (M y * M y * M z + M y * M z * M y + M z * M y * M y)) := by
      rw [smul_smul]; norm_num
    rw [c6, c5]
    module
  -- gradient of q
  have hqy : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ), ∑ i, ∑ j, ∑ k, (∑ a, y a * Q a i j k) * x i * x j * x k =
      (e ⬝ᵥ x) * (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) := by
    intro y x
    have k1 : ∑ i, ∑ j, ∑ k, (∑ a, y a * Q a i j k) * x i * x j * x k =
        ∑ a, y a * ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
        (s' := fun _ => Finset.univ) (by simp)]
      rw [show (∑ a, ∑ i, ∑ j, ∑ k, y a * (Q a i j k * x i * x j * x k)) =
        ∑ i, ∑ a, ∑ j, ∑ k, y a * (Q a i j k * x i * x j * x k) from Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (∑ a, ∑ j, ∑ k, y a * (Q a i j k * x i * x j * x k)) =
        ∑ j, ∑ a, ∑ k, y a * (Q a i j k * x i * x j * x k) from Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    rw [k1, ← pM]
    have k2 : ∀ s, (y ᵥ* J) s = ∑ a, y a * J a s := fun s => rfl
    have k3 : e ⬝ᵥ x = ∑ i, e i * x i := rfl
    simp only [hq, k2, ← k3, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  have hG : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ) i, ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k) =
      3 * ∑ j, ∑ k, (∑ a, y a * Q a i j k) * x j * x k := by
    intro y x i
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  have Gd : ∀ (y : Fin 10 → ℝ) (x d : Fin 21 → ℝ),
      ∑ i, d i * (∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) =
        (e ⬝ᵥ d) * (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) + 2 * (e ⬝ᵥ x) * (d ⬝ᵥ M (y ᵥ* J) *ᵥ x) := by
    intro y x d
    simp only [hG]
    refine gradient (fun i j k => ∑ a, y a * Q a i j k) (M (y ᵥ* J)) e ?_ (hMs _) (hqy y) x d
    intro i j k
    exact ⟨Finset.sum_congr rfl fun a _ => by rw [(hQ a i j k).1],
      Finset.sum_congr rfl fun a _ => by rw [(hQ a i j k).2]⟩
  have he' : e ⬝ᵥ e = 1 := he
  have eM : ∀ y x, e ⬝ᵥ (M y *ᵥ x) = 0 := by
    intro y x; rw [← mv_sym (hMs y), hMe, zero_dotProduct]
  have Mx' : ∀ y x, M y *ᵥ (x + (1 - e ⬝ᵥ x) • e) = M y *ᵥ x := by
    intro y x; rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMe, smul_zero, add_zero]
  have ex' : ∀ x, e ⬝ᵥ (x + (1 - e ⬝ᵥ x) • e) = 1 := by
    intro x; rw [dotProduct_add, dotProduct_smul, he', smul_eq_mul]; ring
  -- M(y) and M(Jy) anticommute
  have F1 : ∀ y, M y * M (y ᵥ* J) + M (y ᵥ* J) * M y = 0 := by
    intro y
    refine sym_zero _ ?_ fun x => ?_
    · rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hMs, hMs, add_comm]
    · have h := g1 y (x + (1 - e ⬝ᵥ x) • e)
      rw [Gd, ex', Mx', Mx', eM] at h
      have k : (M y *ᵥ x) ⬝ᵥ (M (y ᵥ* J) *ᵥ x) = 0 := by linarith
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← mv_sym (hMs y), k, ← mv_sym (hMs (y ᵥ* J)), dotProduct_comm, k, add_zero]
  have F2 : ∀ y, M y * M y * M (y ᵥ* J) = (y ⬝ᵥ y) • M (y ᵥ* J) := by
    intro y
    have c1 : M y * M y * M (y ᵥ* J) = M (y ᵥ* J) * (M y * M y) := by
      have h1 : M y * M (y ᵥ* J) = -(M (y ᵥ* J) * M y) := eq_neg_of_add_eq_zero_left (F1 y)
      rw [Matrix.mul_assoc, h1, Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    rw [← sub_eq_zero]
    refine sym_zero _ ?_ fun x => ?_
    · rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, hMs, hMs, ← c1]
    · have h := g2 y (x + (1 - e ⬝ᵥ x) • e)
      have hq1 := hqy y (x + (1 - e ⬝ᵥ x) • e)
      have k1 : ∑ a, y a * ∑ i, ∑ j, ∑ k, Q a i j k * (x + (1 - e ⬝ᵥ x) • e) i * (x + (1 - e ⬝ᵥ x) • e) j *
          (x + (1 - e ⬝ᵥ x) • e) k = x ⬝ᵥ M (y ᵥ* J) *ᵥ x := by
        have k3 : ∑ i, e i * (x + (1 - e ⬝ᵥ x) • e) i = 1 := ex' x
        have k4 : ∀ s, (x + (1 - e ⬝ᵥ x) • e) ⬝ᵥ A s *ᵥ (x + (1 - e ⬝ᵥ x) • e) = x ⬝ᵥ A s *ᵥ x := by
          intro s
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAe, smul_zero, add_zero, add_dotProduct,
            smul_dotProduct, ← mv_sym (hA s) e x, hAe, zero_dotProduct, smul_zero, add_zero]
        simp only [hq, k3, k4, one_mul]
        rw [← pM]
        have k2 : ∀ s, (y ᵥ* J) s = ∑ a, y a * J a s := fun s => rfl
        simp only [k2, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
      rw [Gd, ex', k1, ← Matrix.mulVec_mulVec, Mx', eM, Mx', Matrix.mulVec_mulVec] at h
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ← Matrix.mulVec_mulVec, ← mv_sym (by rw [Matrix.transpose_mul, hMs])]
      have k5 : y ⬝ᵥ y = ∑ s, y s * y s := rfl
      rw [k5]
      linarith
  have hYv : ∀ y : Fin 10 → ℝ, y ᵥ* J = -(J *ᵥ y) := by
    intro y; rw [← Matrix.mulVec_transpose, hJ, Matrix.neg_mulVec]
  have hYY : ∀ y : Fin 10 → ℝ, (y ᵥ* J) ⬝ᵥ (y ᵥ* J) = y ⬝ᵥ y := by
    intro y
    nth_rw 2 [hYv y]
    rw [dotProduct_neg, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hJJ, Matrix.neg_mulVec,
      Matrix.one_mulVec, dotProduct_neg, neg_neg]
  have hyY : ∀ y : Fin 10 → ℝ, y ⬝ᵥ (y ᵥ* J) = 0 := by
    intro y
    have h1 : y ⬝ᵥ (y ᵥ* J) = -(y ⬝ᵥ (J *ᵥ y)) := by rw [hYv, dotProduct_neg]
    have h2 : y ⬝ᵥ (y ᵥ* J) = y ⬝ᵥ (J *ᵥ y) := by rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    linarith
  -- the unit case
  have unit : ∀ y z : Fin 10 → ℝ, y ⬝ᵥ y = 1 → M y * M z * M y =
      (y ⬝ᵥ z) • M y - ((y ᵥ* J) ⬝ᵥ z) • M (y ᵥ* J) := by
    intro y z hy
    have c0 : M y * M y * M y = M y := by rw [cube, hy, one_smul]
    have key : ∀ x, M y *ᵥ (M y *ᵥ x) = x → x ⬝ᵥ M z *ᵥ x =
        (y ⬝ᵥ z) * (x ⬝ᵥ M y *ᵥ x) + ((y ᵥ* J) ⬝ᵥ z) * (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) := by
      intro x hx
      have ex : e ⬝ᵥ x = 0 := by rw [← hx]; exact eM _ _
      have h := g4 y x
      have t1 : ∑ i, (∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) ^ 2 = (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) ^ 2 := by
        have k1 : ∀ i, ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k) = e i * (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) := by
          intro i
          have := Gd y x (Pi.single i 1)
          rw [ex] at this
          simpa [Pi.single_apply] using this
        simp only [k1, mul_pow, ← Finset.sum_mul]
        rw [show ∑ i, e i ^ 2 = 1 by rw [← he]; exact Finset.sum_congr rfl fun i _ => by ring, one_mul]
      have t2 : ∀ s, ∑ i, (A s *ᵥ x) i * ((M y * M y) *ᵥ x) i = x ⬝ᵥ A s *ᵥ x := by
        intro s
        rw [← Matrix.mulVec_mulVec, hx]; exact dotProduct_comm _ _
      have t3 : ∑ i, (M y *ᵥ x) i ^ 2 = x ⬝ᵥ x := by
        have : (M y *ᵥ x) ⬝ᵥ (M y *ᵥ x) = x ⬝ᵥ x := by rw [mv_sym (hMs y), hx]
        rw [← this]; exact Finset.sum_congr rfl fun i _ => by ring
      have t4 : ∀ w, (M w *ᵥ x) ⬝ᵥ (M y *ᵥ x) = (y ⬝ᵥ w) * (x ⬝ᵥ x) := by
        intro w
        have p := congrArg (fun B => (B *ᵥ x) ⬝ᵥ (M y *ᵥ x)) (pol y w)
        simp only [Matrix.add_mulVec, add_dotProduct, ← Matrix.mulVec_mulVec, hx, Matrix.smul_mulVec,
          smul_dotProduct, smul_eq_mul, hy, one_mul] at p
        rw [mv_sym (hMs y) (M y *ᵥ (M w *ᵥ x)), hx, mv_sym (hMs y) (M w *ᵥ (M y *ᵥ x)), hx, mv_sym (hMs y) (M w *ᵥ x) x,
          mv_sym (hMs y) x (M y *ᵥ x), hx] at p
        have p2 : (M w *ᵥ (M y *ᵥ x)) ⬝ᵥ x = (M w *ᵥ x) ⬝ᵥ (M y *ᵥ x) := by
          rw [mv_sym (hMs w), dotProduct_comm]
        have p3 : (M y *ᵥ (M w *ᵥ x)) ⬝ᵥ x = (M w *ᵥ x) ⬝ᵥ (M y *ᵥ x) := mv_sym (hMs y) _ _
        first
          | linarith
          | (simp only [p2, p3] at p; linarith)
      have t5 : ∀ s, ∑ i, (A s *ᵥ x) i * (M y *ᵥ x) i = y s * (x ⬝ᵥ x) := by
        intro s
        have k1 : M (Pi.single s 1) = A s := by
          rw [hM, Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
        have := t4 (Pi.single s 1)
        rw [k1] at this
        simp only [dotProduct_single, mul_one] at this
        exact this
      have hy' : ∑ s, y s * y s = 1 := hy
      have hxx : ∑ i, x i * x i = x ⬝ᵥ x := rfl
      simp only [t1, t2, t3, t5, hy', pM y, hxx, mul_pow, ← Finset.sum_mul] at h
      have hy2 : ∑ s, y s ^ 2 = 1 := by rw [← hy']; exact Finset.sum_congr rfl fun i _ => by ring
      have h0 : ∑ s, (x ⬝ᵥ A s *ᵥ x) * (x ⬝ᵥ A s *ᵥ x) = ∑ s, (x ⬝ᵥ A s *ᵥ x) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hy2, h0] at h
      have h5 : ∑ s, (x ⬝ᵥ A s *ᵥ x) ^ 2 = (x ⬝ᵥ M y *ᵥ x) ^ 2 + (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) ^ 2 := by linarith
      have hY2 : ∑ s, (y ᵥ* J) s ^ 2 = 1 := by
        have := hYY y; rw [hy] at this; rw [← this]; exact Finset.sum_congr rfl fun i _ => by ring
      have hyY2 : ∑ s, y s * (y ᵥ* J) s = 0 := hyY y
      have h6 : ∑ s, ((x ⬝ᵥ A s *ᵥ x) - (x ⬝ᵥ M y *ᵥ x) * y s - (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) * (y ᵥ* J) s) ^ 2 = 0 := by
        have q1 := pM y x
        have q2 := pM (y ᵥ* J) x
        generalize x ⬝ᵥ M y *ᵥ x = α at *
        generalize x ⬝ᵥ M (y ᵥ* J) *ᵥ x = β at *
        have : ∑ s, ((x ⬝ᵥ A s *ᵥ x) - α * y s - β * (y ᵥ* J) s) ^ 2 =
            ∑ s, (x ⬝ᵥ A s *ᵥ x) ^ 2 + α ^ 2 * ∑ s, y s ^ 2 + β ^ 2 * ∑ s, (y ᵥ* J) s ^ 2 -
            2 * α * ∑ s, y s * (x ⬝ᵥ A s *ᵥ x) - 2 * β * ∑ s, (y ᵥ* J) s * (x ⬝ᵥ A s *ᵥ x) +
            2 * α * β * ∑ s, y s * (y ᵥ* J) s := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, h5, hy2, hY2, q1, q2, hyY2]; ring
      have h7 : ∀ s, (x ⬝ᵥ A s *ᵥ x) = (x ⬝ᵥ M y *ᵥ x) * y s + (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) * (y ᵥ* J) s := by
        intro s
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg _)).1 h6 s (Finset.mem_univ s)
        have := pow_eq_zero_iff (two_ne_zero) |>.1 this
        linarith
      rw [← pM z]
      simp only [dotProduct, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have := h7 s
      simp only [dotProduct] at this
      rw [this]; ring
    -- as a matrix identity
    have hPt : (M y * M y).transpose = M y * M y := by rw [Matrix.transpose_mul, hMs]
    have m1 : (M y * M y) * (M z - (y ⬝ᵥ z) • M y - ((y ᵥ* J) ⬝ᵥ z) • M (y ᵥ* J)) * (M y * M y) = 0 := by
      refine sym_zero _ ?_ fun x => ?_
      · simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul, hMs, Matrix.mul_assoc]
      · have k := key ((M y * M y) *ᵥ x) (by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, c0])
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← mv_sym hPt, Matrix.sub_mulVec, Matrix.sub_mulVec,
          dotProduct_sub, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, k]
        ring
    have f1 : M y * M (y ᵥ* J) = -(M (y ᵥ* J) * M y) := eq_neg_of_add_eq_zero_left (F1 y)
    have f2 : M y * M y * M (y ᵥ* J) = M (y ᵥ* J) := by rw [F2, hy, one_smul]
    have f3 : M y * M (y ᵥ* J) * M y = -M (y ᵥ* J) := by
      have : M (y ᵥ* J) * M y = -(M y * M (y ᵥ* J)) := by rw [f1, neg_neg]
      rw [Matrix.mul_assoc, this, Matrix.mul_neg, ← Matrix.mul_assoc, f2]
    have m2 : M y * ((M y * M y) * (M z - (y ⬝ᵥ z) • M y - ((y ᵥ* J) ⬝ᵥ z) • M (y ᵥ* J)) * (M y * M y)) * M y =
        (M y * M y * M y) * (M z - (y ⬝ᵥ z) • M y - ((y ᵥ* J) ⬝ᵥ z) • M (y ᵥ* J)) * (M y * M y * M y) := by
      simp only [Matrix.mul_assoc]
    rw [m1, c0, Matrix.mul_zero, Matrix.zero_mul] at m2
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, c0, f3] at m2
    have m4 : M y * M z * M y = (y ⬝ᵥ z) • M y + ((y ᵥ* J) ⬝ᵥ z) • -M (y ᵥ* J) := by
      have := m2.symm
      rw [sub_sub, sub_eq_zero] at this
      exact this
    rw [m4, smul_neg, sub_eq_add_neg]
  -- scaling
  intro y z
  change M y * M z * M y = (y ⬝ᵥ z) • M y - ((y ᵥ* J) ⬝ᵥ z) • M (y ᵥ* J)
  by_cases hy : y = 0
  · subst hy
    have : M 0 = 0 := by simp [hM]
    simp [this]
  · have hp : 0 < y ⬝ᵥ y := by
      have h1 : (0:ℝ) ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact lt_of_le_of_ne h1 fun h => hy (dotProduct_self_eq_zero.1 h.symm)
    obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, r ≠ 0 ∧ r * r = y ⬝ᵥ y :=
      ⟨√(y ⬝ᵥ y), (Real.sqrt_pos.2 hp).ne', Real.mul_self_sqrt hp.le⟩
    have hu := unit (r⁻¹ • y) z (by
      rw [smul_dotProduct, dotProduct_smul, ← hr2, smul_eq_mul, smul_eq_mul]; field_simp)
    have hyr : y = r • (r⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    generalize r⁻¹ • y = w at hu hyr
    subst hyr
    simp only [Matrix.smul_vecMul, hsm, smul_dotProduct, Matrix.smul_mul, Matrix.mul_smul, hu, smul_sub, smul_smul,
      smul_eq_mul]
    congr 1 <;> congr 1 <;> ring

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 A Q v
  have h1' := h1 A Q v
  dsimp only at h1' ⊢
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  obtain ⟨e, J, he, hAe, hJ, hJJ, hq⟩ := h1' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  exact h2 A J e a1 a5 he hAe hJ hJJ (relR A Q J e a1 a2 a3 a6 a7 a8 he hAe hJ hJJ hq)

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1

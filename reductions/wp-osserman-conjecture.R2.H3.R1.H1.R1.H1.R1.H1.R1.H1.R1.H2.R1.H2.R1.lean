import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Sub-reduction of the ideal-to-J-structure step on R^21 for type (21, 10):
-- * H1: Common kernel existence: under the hypotheses of H2, there exists a unit vector e in R^21
--   annihilated by all 10 shape operators A_0, ..., A_9.
-- * Proved here: from any common unit kernel vector e, defining J a s = <v a s, e> produces a
--   complex structure J on R^10 (J^T = -J, J^2 = -1), yields M(y) M(Jy) + M(Jy) M(y) = 0 and
--   M(y)^2 = M(Jy)^2 for all y, extracts <M(Jy) x, g(y, x)> = 0 and sum_a (J p)_a q_a = 0 on
--   e^perp, projects v to e^perp while preserving A_s v_{a,t} + A_t v_{a,s} = 0, and assembles
--   q_a(x) = <e, x> sum_s J a s p_s(x) from H2.
-- * H2: Vanishing of q_a on e^perp given (e, J) and the full anticomm / square / OT identities.
--
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Common kernel existence for type (21, 10): under the 21-dimensional Ozeki-Takeuchi equations
and the ideal representation with A_s v_{a,t} + A_t v_{a,s} = 0, there exists a unit vector e in
R^21 in the common kernel of all 10 shape operators A_0, ..., A_9. -/
def H1 : Prop :=
  ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (v : Fin 10 → Fin 10 → (Fin 21 → ℝ)),
    let p := fun s x => ∑ i, ∑ j, A s i j * x i * x j
    let q := fun a x => ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k
    let g := fun y x i => ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)
    let M := fun y : Fin 10 → ℝ => ∑ s, y s • A s
    let Ax := fun s x i => ∑ j, A s i j * x j
    let ny := fun y : Fin 10 → ℝ => ∑ s, y s * y s
    let nx := fun x : Fin 21 → ℝ => ∑ i, x i * x i
    (∀ s, (A s).transpose = A s) → (∀ a i j k, Q a i j k = Q a j i k) → (∀ a i j k, Q a i j k = Q a i k j) →
    (∀ y, M y * M y * M y = ny y • M y) → (∀ s, (A s).trace = 0) → (∀ y, (M y * M y).trace = 12 * ny y) →
    (∀ y x, ∑ i, (M y).mulVec x i * g y x i = 0) →
    (∀ y x, ∑ i, (M y * M y).mulVec x i * g y x i = 2 * ny y * ∑ a, y a * q a x) →
    (∀ y x, (∑ s, y s * p s x) ^ 2 + (∑ i, g y x i ^ 2) + 3 * ny y * (∑ s, p s x ^ 2) -
      4 * (∑ s, p s x * ∑ i, Ax s x i * (M y * M y).mulVec x i) - 4 * nx x * (∑ i, (M y).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, Ax s x i * (M y).mulVec x i) ^ 2) = 0) →
    (∀ x, ∑ s, p s x * q s x = 0) →
    (∀ x, (∑ s, q s x ^ 2) + (∑ i, (∑ s, p s x * Ax s x i) ^ 2) = nx x * ∑ s, p s x ^ 2) →
    (∀ a x, q a x = ∑ s, (∑ i, v a s i * x i) * p s x) →
    (∀ a s t, (A s).mulVec (v a t) + (A t).mulVec (v a s) = 0) →
    ∃ e : Fin 21 → ℝ, (∑ i, e i * e i = 1) ∧ ∀ s, (A s).mulVec e = 0

/-- Vanishing of the cubic forms q_a on e^perp given a unit common kernel vector e, the complex
structure J on R^10 with M(y) M(Jy) + M(Jy) M(y) = 0 and M(y)^2 = M(Jy)^2, and the projected
ideal coefficients v' in e^perp. -/
def H2 : Prop :=
  ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (v : Fin 10 → Fin 10 → (Fin 21 → ℝ)) (e : Fin 21 → ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ),
    let p := fun s x => ∑ i, ∑ j, A s i j * x i * x j
    let q := fun a x => ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k
    let g := fun y x i => ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)
    let M := fun y : Fin 10 → ℝ => ∑ s, y s • A s
    let Ax := fun s x i => ∑ j, A s i j * x j
    let ny := fun y : Fin 10 → ℝ => ∑ s, y s * y s
    let nx := fun x : Fin 21 → ℝ => ∑ i, x i * x i
    (∀ s, (A s).transpose = A s) → (∀ a i j k, Q a i j k = Q a j i k) → (∀ a i j k, Q a i j k = Q a i k j) →
    (∀ y, M y * M y * M y = ny y • M y) → (∀ s, (A s).trace = 0) → (∀ y, (M y * M y).trace = 12 * ny y) →
    (∀ y x, ∑ i, (M y).mulVec x i * g y x i = 0) →
    (∀ y x, ∑ i, (M y * M y).mulVec x i * g y x i = 2 * ny y * ∑ a, y a * q a x) →
    (∀ y x, (∑ s, y s * p s x) ^ 2 + (∑ i, g y x i ^ 2) + 3 * ny y * (∑ s, p s x ^ 2) -
      4 * (∑ s, p s x * ∑ i, Ax s x i * (M y * M y).mulVec x i) - 4 * nx x * (∑ i, (M y).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, Ax s x i * (M y).mulVec x i) ^ 2) = 0) →
    (∀ x, ∑ s, p s x * q s x = 0) →
    (∀ x, (∑ s, q s x ^ 2) + (∑ i, (∑ s, p s x * Ax s x i) ^ 2) = nx x * ∑ s, p s x ^ 2) →
    (∑ i, e i * e i = 1) → (∀ s, (A s).mulVec e = 0) →
    J.transpose = -J → J * J = -1 →
    (∀ a s, ∑ i, v a s i * e i = 0) →
    (∀ a x, ∑ i, e i * x i = 0 → q a x = ∑ s, (∑ i, v a s i * x i) * p s x) →
    (∀ a s t, (A s).mulVec (v a t) + (A t).mulVec (v a s) = 0) →
    (∀ y, M y * M (J.mulVec y) + M (J.mulVec y) * M y = 0) →
    (∀ y, M y * M y = M (J.mulVec y) * M (J.mulVec y)) →
    (∀ y x, ∑ i, e i * x i = 0 → ∑ i, (M (J.mulVec y)).mulVec x i * g y x i = 0) →
    (∀ x, ∑ i, e i * x i = 0 → ∑ a, (∑ s, J a s * p s x) * q a x = 0) →
    ∀ a x, ∑ i, e i * x i = 0 → q a x = 0

section Helpers

private lemma poly2_zero {a0 a1 a2 : ℝ}
    (h : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma poly3_zero {a0 a1 a2 a3 : ℝ}
    (h : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma symm3_add_smul {n : ℕ} {S : Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ a b c, S a b c = S b a c) (h2 : ∀ a b c, S a b c = S a c b)
    (v u : Fin n → ℝ) (r : ℝ) :
    (∑ a, ∑ b, ∑ c, S a b c * (v + r • u) a * (v + r • u) b * (v + r • u) c) =
      (∑ a, ∑ b, ∑ c, S a b c * v a * v b * v c) +
      3 * r * (∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c) +
      3 * r ^ 2 * (∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c) +
      r ^ 3 * (∑ a, ∑ b, ∑ c, S a b c * u a * u b * u c) := by
  have l2 : ∑ a, ∑ b, ∑ c, S a b c * v a * u b * v c = ∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_; rw [h1 b a c]; ring
  have l3 : ∑ a, ∑ b, ∑ c, S a b c * v a * v b * u c = ∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c := by
    rw [← l2]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_; rw [h2 a c b]; ring
  have q2 : ∑ a, ∑ b, ∑ c, S a b c * u a * v b * u c = ∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c := by
    refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_; rw [h2 a c b]; ring
  have q3 : ∑ a, ∑ b, ∑ c, S a b c * v a * u b * u c = ∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c := by
    rw [← q2, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_; rw [h1 b a c]; ring
  have hex : (∑ a, ∑ b, ∑ c, S a b c * (v + r • u) a * (v + r • u) b * (v + r • u) c) =
      (∑ a, ∑ b, ∑ c, S a b c * v a * v b * v c) +
      r * ((∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c) +
           (∑ a, ∑ b, ∑ c, S a b c * v a * u b * v c) +
           (∑ a, ∑ b, ∑ c, S a b c * v a * v b * u c)) +
      r ^ 2 * ((∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c) +
               (∑ a, ∑ b, ∑ c, S a b c * u a * v b * u c) +
               (∑ a, ∑ b, ∑ c, S a b c * v a * u b * u c)) +
      r ^ 3 * (∑ a, ∑ b, ∑ c, S a b c * u a * u b * u c) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [hex, l2, l3, q2, q3]; ring

private lemma symm_mat_eq_of_quad {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.transpose = M) (hN : N.transpose = N)
    (h : ∀ x : Fin n → ℝ, ∑ i, ∑ j, M i j * x i * x j = ∑ i, ∑ j, N i j * x i * x j) :
    M = N := by
  have hdiff : ∀ x : Fin n → ℝ, ∑ i, ∑ j, (M - N) i j * x i * x j = 0 := by
    intro x; have hx := h x
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; linarith
  have hsym : ∀ i j, (M - N) j i = (M - N) i j := by
    intro i j
    have e1 := congrFun (congrFun hM i) j; have e2 := congrFun (congrFun hN i) j
    simp only [Matrix.transpose_apply] at e1 e2; simp only [Matrix.sub_apply, e1, e2]
  ext i j
  have hp := hdiff (Pi.single i 1 + Pi.single j 1)
  have hm := hdiff (Pi.single i 1 - Pi.single j 1)
  have hquad : ∀ u v : Fin n → ℝ,
      (∑ a, ∑ b, (M - N) a b * (u a + v a) * (u b + v b)) -
      (∑ a, ∑ b, (M - N) a b * (u a - v a) * (u b - v b)) =
      4 * ∑ a, ∑ b, (M - N) a b * u a * v b := by
    intro u v
    have hsw : ∑ a, ∑ b, (M - N) a b * v a * u b = ∑ a, ∑ b, (M - N) a b * u a * v b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsym a b]; ring
    have hexp : (∑ a, ∑ b, (M - N) a b * (u a + v a) * (u b + v b)) -
        (∑ a, ∑ b, (M - N) a b * (u a - v a) * (u b - v b)) =
        2 * (∑ a, ∑ b, (M - N) a b * u a * v b) + 2 * (∑ a, ∑ b, (M - N) a b * v a * u b) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    linarith
  have hbil := hquad (Pi.single i 1) (Pi.single j 1)
  simp only [Pi.add_apply, Pi.sub_apply] at hp hm
  have hsing : ∑ a, ∑ b, (M - N) a b * (Pi.single i (1 : ℝ) : Fin n → ℝ) a *
      (Pi.single j (1 : ℝ) : Fin n → ℝ) b = (M - N) i j := by
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  rw [hp, hm, hsing] at hbil
  have : (M - N) i j = 0 := by linarith
  simp only [Matrix.sub_apply] at this; linarith

private lemma exists_orth10_sending_e0 {y : Fin 10 → ℝ} (hy : ∑ s, y s * y s = 1) :
    ∃ R : Matrix (Fin 10) (Fin 10) ℝ, R.transpose * R = 1 ∧ ∀ s, R s 0 = y s := by
  by_cases hye : y = Pi.single 0 1
  · refine ⟨1, by simp, fun s => ?_⟩
    rw [hye]; by_cases hs : s = 0 <;> simp [hs, Matrix.one_apply]
  · set e0 : Fin 10 → ℝ := Pi.single 0 1
    set w : Fin 10 → ℝ := y - e0
    have hnw_pos : 0 < ∑ s, w s * w s := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => mul_self_nonneg _) fun h0 =>
        sub_ne_zero.2 hye (funext fun s => mul_self_eq_zero.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 h0.symm s (Finset.mem_univ s)))
    set nw := ∑ s, w s * w s
    set R : Matrix (Fin 10) (Fin 10) ℝ := 1 - (2 / nw) • Matrix.vecMulVec w w
    have hRT : R.transpose = R := by
      simp [R, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    have hRR : R * R = 1 := by
      have hvw : Matrix.vecMulVec w w * Matrix.vecMulVec w w = nw • Matrix.vecMulVec w w := by
        ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
          nw, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      calc R * R
          = (1 - (2 / nw) • Matrix.vecMulVec w w) * (1 - (2 / nw) • Matrix.vecMulVec w w) := rfl
        _ = 1 - (2 / nw) • Matrix.vecMulVec w w - (2 / nw) • Matrix.vecMulVec w w +
            ((2 / nw) * (2 / nw)) • (Matrix.vecMulVec w w * Matrix.vecMulVec w w) := by
              ext i j
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
                Matrix.smul_apply, smul_eq_mul]
              ring
        _ = 1 := by
              rw [hvw, smul_smul]
              ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                Matrix.one_apply, smul_eq_mul]
              field_simp [hnw_pos.ne']; ring
    have hnw_eq : nw = 2 - 2 * y 0 := by
      have hex : ∑ s, (y s - e0 s) * (y s - e0 s) =
          (∑ s, y s * y s) - 2 * (∑ s, y s * e0 s) + ∑ s, e0 s * e0 s := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      have hye0 : ∑ s, y s * e0 s = y 0 := by
        rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [e0, Pi.single_eq_of_ne hs]) (by simp)]; simp [e0]
      have he02 : ∑ s, e0 s * e0 s = 1 := by simp [e0, Pi.single_apply]
      change ∑ s, (y s - e0 s) * (y s - e0 s) = 2 - 2 * y 0
      rw [hex, hy, hye0, he02]; ring
    refine ⟨R, by rw [hRT, hRR], fun s => ?_⟩
    simp only [R, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, w, Pi.sub_apply, e0]
    have h1 : (if s = 0 then (1 : ℝ) else 0) = (Pi.single 0 (1 : ℝ) : Fin 10 → ℝ) s := by
      by_cases hs : s = 0 <;> simp [hs]
    rw [h1]; simp only [Pi.single_eq_same]
    field_simp [hnw_pos.ne']; rw [hnw_eq]; ring

private lemma dot_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M)
    (u v : Fin n → ℝ) :
    ∑ i, (M.mulVec u i) * v i = ∑ i, u i * (M.mulVec v i) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : M j i = M i j := congrFun (congrFun hM i) j; rw [hji]; ring

private def pform (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (s : Fin 10) (x : Fin 21 → ℝ) : ℝ :=
  ∑ i, ∑ j, A s i j * x i * x j

private def qform (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ) (a : Fin 10) (x : Fin 21 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k

private def gqform (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ) (a : Fin 10) (x : Fin 21 → ℝ) (i : Fin 21) : ℝ :=
  3 * ∑ j, ∑ k, Q a i j k * x j * x k

private def Ay_of (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (y : Fin 10 → ℝ) : Matrix (Fin 21) (Fin 21) ℝ :=
  ∑ s, y s • A s

private lemma exists_unit_p_eq
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (hATr : ∀ s, (A s).trace = 0)
    (hAy2Tr : ∀ y : Fin 10 → ℝ, (Ay_of A y * Ay_of A y).trace = 12 * ∑ s, y s * y s)
    (e : Fin 21 → ℝ) (hAe : ∀ s, (A s).mulVec e = 0)
    (y : Fin 10 → ℝ) (hy : ∑ s, y s * y s = 1) :
    ∃ x : Fin 21 → ℝ, (∑ i, e i * x i = 0) ∧ ∀ s, pform A s x = y s := by
  set A0 := Ay_of A y
  have hA0T : A0.transpose = A0 := by
    simp only [A0, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hA03 : A0 * A0 * A0 = A0 := by have h := hAy3 y; rw [hy, one_smul] at h; exact h
  have hA03' : A0 * (A0 * A0) = A0 := by rw [← Matrix.mul_assoc, hA03]
  have hA04 : A0 * A0 * (A0 * A0) = A0 * A0 := by
    calc A0 * A0 * (A0 * A0) = (A0 * A0 * A0) * A0 := by simp only [Matrix.mul_assoc]
      _ = A0 * A0 := by rw [hA03]
  have hA0Tr : A0.trace = 0 := by
    simp only [A0, Ay_of, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [Matrix.trace_smul, hATr s, smul_zero]
  have hA02Tr : (A0 * A0).trace = 12 := by have h := hAy2Tr y; rw [hy, mul_one] at h; exact h
  set Pp : Matrix (Fin 21) (Fin 21) ℝ := (1 / 2 : ℝ) • (A0 * A0 + A0)
  have hPpT : Pp.transpose = Pp := by
    simp [Pp, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, hA0T]
  have hPp_sq : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hA04, hA03', hA03]
    ext i j; simp; ring
  have hA0Pp : A0 * Pp = Pp := by
    simp only [Pp, Matrix.mul_smul, Matrix.mul_add, hA03']; ext i j; simp; ring
  have hPpA0 : Pp * A0 = Pp := by
    have := congrArg Matrix.transpose hA0Pp; simpa [Matrix.transpose_mul, hPpT, hA0T] using this
  have hPpTr : Pp.trace = 6 := by
    simp only [Pp, Matrix.trace_smul, Matrix.trace_add, hA02Tr, hA0Tr, smul_eq_mul]; norm_num
  have hPp_ne : Pp ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero] at hPpTr; norm_num at hPpTr
  have hex_ij : ∃ i j : Fin 21, Pp i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hPp_ne (Matrix.ext hall)
  obtain ⟨i0, j0, hij0⟩ := hex_ij
  set w : Fin 21 → ℝ := Pp.mulVec (Pi.single j0 1)
  have hwi0 : w i0 = Pp i0 j0 := by
    simp only [w, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j0 (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]; simp
  have hnw_pos : 0 < ∑ i, w i * w i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => ?_
    have hi := mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0.symm i0 (Finset.mem_univ i0))
    rw [hwi0] at hi; exact hij0 hi
  set r := Real.sqrt (∑ i, w i * w i)
  have hr2 : r ^ 2 = ∑ i, w i * w i := Real.sq_sqrt hnw_pos.le
  set x : Fin 21 → ℝ := r⁻¹ • w
  have hnx : ∑ i, x i * x i = 1 := by
    have : ∑ i, (r⁻¹ * w i) * (r⁻¹ * w i) = (r ^ 2)⁻¹ * ∑ i, w i * w i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [x, Pi.smul_apply, smul_eq_mul, this, hr2, inv_mul_cancel₀ hnw_pos.ne']
  have hPpx : Pp.mulVec x = x := by
    simp only [x, w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPp_sq]
  have hA0x : A0.mulVec x = x := by
    rw [← hPpx, Matrix.mulVec_mulVec, hA0Pp]
  have hA0e : A0.mulVec e = 0 := by
    simp only [A0, Ay_of, Matrix.sum_mulVec, Matrix.smul_mulVec]
    exact Finset.sum_eq_zero fun s _ => by rw [hAe s, smul_zero]
  have hex : ∑ i, e i * x i = 0 := by
    rw [← hA0x, ← dot_mulVec_symm hA0T e x, hA0e]; simp
  obtain ⟨R, hRorth, hR0⟩ := exists_orth10_sending_e0 hy
  have hR' : R * R.transpose = 1 := mul_eq_one_comm.1 hRorth
  let At : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ := fun t => ∑ s, R s t • A s
  have hAt0 : At 0 = A0 := by
    simp only [At, A0, Ay_of]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
  have hp_At0 : pform At 0 x = 1 := by
    have h1 : pform At 0 x = ∑ i, x i * A0.mulVec x i := by
      simp only [pform, hAt0, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hA0x, hnx]
  have hp_At_tail : ∀ t : Fin 10, t ≠ 0 → pform At t x = 0 := by
    intro t ht
    set z : Fin 10 → ℝ := fun s => R s t
    have hzy : ∑ s, y s * z s = 0 := by
      have h := congrFun (congrFun hRorth 0) t
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ht.symm, ite_false] at h
      rw [← h]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
    have hlin : ∀ c : ℝ, Ay_of A (y + c • z) = A0 + c • At t := by
      intro c; ext i j
      simp only [A0, At, z, Ay_of, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun s _ => by ring
    have hnorm : ∀ c : ℝ, ∑ s, (y + c • z) s * (y + c • z) s = 1 + c ^ 2 * ∑ s, z s * z s := by
      intro c
      have hexp : ∑ s, (y s + c * z s) * (y s + c * z s) =
          (∑ s, y s * y s) + 2 * c * (∑ s, y s * z s) + c ^ 2 * ∑ s, z s * z s := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp, hy, hzy] using by ring
    have hpol1 : A0 * A0 * At t + A0 * At t * A0 + At t * (A0 * A0) = At t := by
      ext i j
      have hpoly : ∀ c : ℝ,
          ((A0 * A0 * A0) i j - A0 i j) +
          ((A0 * A0 * At t + A0 * At t * A0 + At t * (A0 * A0)) i j - At t i j) * c +
          ((A0 * (At t * At t) + At t * A0 * At t + (At t * At t) * A0) i j - ((∑ s, z s * z s) • A0) i j) * c ^ 2 +
          ((At t * At t * At t) i j - ((∑ s, z s * z s) • At t) i j) * c ^ 3 = 0 := by
        intro c
        have h := congrFun (congrFun (hAy3 (y + c • z)) i) j
        rw [hlin c, hnorm c] at h
        have hexp : (A0 + c • At t) * (A0 + c • At t) * (A0 + c • At t) =
            (A0 * A0 * A0) +
            c • (A0 * A0 * At t + A0 * At t * A0 + At t * (A0 * A0)) +
            (c ^ 2) • (A0 * (At t * At t) + At t * A0 * At t + (At t * At t) * A0) +
            (c ^ 3) • (At t * At t * At t) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.mul_assoc]
          ext a b; simp; ring
        rw [hexp] at h
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢; linarith
      linarith [(poly3_zero hpoly).2.1]
    have hpp : Pp * At t * Pp = 0 := by
      have h := congrArg (fun M => Pp * M * Pp) hpol1
      have e1 : Pp * (A0 * A0 * At t) * Pp = Pp * At t * Pp := by
        calc Pp * (A0 * A0 * At t) * Pp = ((Pp * A0) * A0) * At t * Pp := by simp only [Matrix.mul_assoc]
          _ = Pp * At t * Pp := by rw [hPpA0, hPpA0]
      have e2 : Pp * (A0 * At t * A0) * Pp = Pp * At t * Pp := by
        calc Pp * (A0 * At t * A0) * Pp = (Pp * A0) * At t * (A0 * Pp) := by simp only [Matrix.mul_assoc]
          _ = Pp * At t * Pp := by rw [hPpA0, hA0Pp]
      have e3 : Pp * (At t * (A0 * A0)) * Pp = Pp * At t * Pp := by
        calc Pp * (At t * (A0 * A0)) * Pp = Pp * At t * (A0 * (A0 * Pp)) := by simp only [Matrix.mul_assoc]
          _ = Pp * At t * Pp := by rw [hA0Pp, hA0Pp]
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3] at h
      ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢; linarith
    have h1 : pform At t x = ∑ i, x i * (Pp * At t * Pp).mulVec x i := by
      have hmv : (Pp * At t * Pp).mulVec x = Pp.mulVec ((At t).mulVec x) := by
        simp only [← Matrix.mulVec_mulVec, hPpx]
      rw [hmv, ← dot_mulVec_symm hPpT, hPpx]
      simp only [pform, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hpp, Matrix.zero_mulVec]; simp
  refine ⟨x, hex, fun s => ?_⟩
  have hpt : ∀ t, pform At t x = ∑ r, R r t * pform A r x := fun t => by
    simp only [pform, At, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hinv : ∑ t, R s t * pform At t x = pform A s x := by
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow : ∀ r : Fin 10, ∑ t, R s t * (R r t * pform A r x) = (if s = r then 1 else 0) * pform A r x := fun r => by
      have h := congrFun (congrFun hR' s) r
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      rw [← h, Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hrow]
    rw [Finset.sum_eq_single s (fun r _ hr => by simp [Ne.symm hr]) (by simp)]; simp
  rw [← hinv, Finset.sum_eq_single 0 (fun t _ ht => by rw [hp_At_tail t ht, mul_zero]) (by simp), hp_At0, mul_one, hR0 s]

private lemma extract_J_props
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (v : Fin 10 → Fin 10 → (Fin 21 → ℝ))
    (e : Fin 21 → ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (hATr : ∀ s, (A s).trace = 0)
    (hAy2Tr : ∀ y : Fin 10 → ℝ, (Ay_of A y * Ay_of A y).trace = 12 * ∑ s, y s * y s)
    (hPQ : ∀ x : Fin 21 → ℝ, ∑ s, pform A s x * qform Q s x = 0)
    (h06 : ∀ x : Fin 21 → ℝ, (∑ s, qform Q s x ^ 2) +
      (∑ i, (∑ s, pform A s x * ∑ j, A s i j * x j) ^ 2) = (∑ i, x i * x i) * ∑ s, pform A s x ^ 2)
    (hv : ∀ a x, qform Q a x = ∑ s, (∑ i, v a s i * x i) * pform A s x)
    (he1 : ∑ i, e i * e i = 1) (hAe : ∀ s, (A s).mulVec e = 0) :
    let J : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun a s => ∑ i, v a s i * e i
    J.transpose = -J ∧ J * J = -1 ∧
    (∀ (s : Fin 10) (c : ℝ) (x : Fin 21 → ℝ), pform A s (c • e + x) = pform A s x) ∧
    (∀ (a : Fin 10) (c : ℝ) (x : Fin 21 → ℝ), qform Q a (c • e + x) = c * (∑ s, J a s * pform A s x) + qform Q a x) ∧
    (∀ x : Fin 21 → ℝ, ∑ i, e i * x i = 0 → ∑ a, (∑ s, J a s * pform A s x) * qform Q a x = 0) := by
  intro J
  have hA_shift : ∀ (s : Fin 10) (c : ℝ) (x : Fin 21 → ℝ),
      (A s).mulVec (c • e + x) = (A s).mulVec x := fun s c x => by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAe s, smul_zero, zero_add]
  have hp_shift : ∀ (s : Fin 10) (c : ℝ) (x : Fin 21 → ℝ),
      pform A s (c • e + x) = pform A s x := fun s c x => by
    have h1 : pform A s (c • e + x) = ∑ i, (c • e + x) i * (A s).mulVec (c • e + x) i := by
      simp only [pform, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : pform A s x = ∑ i, x i * (A s).mulVec x i := by
      simp only [pform, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, hA_shift s c x]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h0 : ∑ i, c * e i * (A s).mulVec x i = 0 := by
      have : ∑ i, c * e i * (A s).mulVec x i = c * ∑ i, e i * (A s).mulVec x i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, ← dot_mulVec_symm (hAT s) e x, hAe s]; simp
    rw [h0, zero_add]
  have hq_shift : ∀ (a : Fin 10) (c : ℝ) (x : Fin 21 → ℝ),
      qform Q a (c • e + x) = c * (∑ s, J a s * pform A s x) + qform Q a x := fun a c x => by
    rw [hv a (c • e + x), hv a x]
    have hper : ∀ s, (∑ i, v a s i * (c • e + x) i) * pform A s (c • e + x) =
        c * (J a s * pform A s x) + (∑ i, v a s i * x i) * pform A s x := fun s => by
      rw [hp_shift s c x]
      have hlin : ∑ i, v a s i * (c • e + x) i = c * J a s + ∑ i, v a s i * x i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, J, Matrix.of_apply]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]; ring
    simp_rw [hper, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h06_split : ∀ x : Fin 21 → ℝ, ∑ i, e i * x i = 0 →
      (∑ a, (∑ s, J a s * pform A s x) ^ 2 = ∑ s, pform A s x ^ 2) ∧
      (∑ a, (∑ s, J a s * pform A s x) * qform Q a x = 0) := by
    intro x hxe
    have hpoly : ∀ c : ℝ,
        ((∑ a, qform Q a x ^ 2) + (∑ i, (∑ s, pform A s x * ∑ j, A s i j * x j) ^ 2) -
          (∑ i, x i * x i) * ∑ s, pform A s x ^ 2) +
        (2 * ∑ a, (∑ s, J a s * pform A s x) * qform Q a x) * c +
        ((∑ a, (∑ s, J a s * pform A s x) ^ 2) - (∑ s, pform A s x ^ 2)) * c ^ 2 = 0 := by
      intro c
      have h := h06 (c • e + x)
      have hq_sq : ∑ a, qform Q a (c • e + x) ^ 2 =
          (∑ a, qform Q a x ^ 2) +
          (2 * ∑ a, (∑ s, J a s * pform A s x) * qform Q a x) * c +
          (∑ a, (∑ s, J a s * pform A s x) ^ 2) * c ^ 2 := by
        simp_rw [hq_shift]
        have e1 : (2 * ∑ a, (∑ s, J a s * pform A s x) * qform Q a x) * c =
            ∑ a, (2 * ((∑ s, J a s * pform A s x) * qform Q a x)) * c := by
          rw [Finset.mul_sum, Finset.sum_mul]
        have e2 : (∑ a, (∑ s, J a s * pform A s x) ^ 2) * c ^ 2 =
            ∑ a, (∑ s, J a s * pform A s x) ^ 2 * c ^ 2 := by
          rw [Finset.sum_mul]
        rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hAx_eq : ∀ s i, ∑ j, A s i j * (c • e + x) j = ∑ j, A s i j * x j := fun s i => by
        change (A s).mulVec (c • e + x) i = (A s).mulVec x i; rw [hA_shift s c x]
      have hnx_eq : ∑ i, (c • e + x) i * (c • e + x) i = c ^ 2 + ∑ i, x i * x i := by
        have hexp : ∑ i, (c * e i + x i) * (c * e i + x i) =
            c ^ 2 * (∑ i, e i * e i) + 2 * c * (∑ i, e i * x i) + ∑ i, x i * x i := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp, he1, hxe] using by ring
      rw [hq_sq, hnx_eq] at h
      simp_rw [hp_shift, hAx_eq] at h
      linarith
    obtain ⟨_, h1, h2⟩ := poly2_zero hpoly
    exact ⟨by linarith, by linarith⟩
  have hPQ_c1 : ∀ x : Fin 21 → ℝ, ∑ a, pform A a x * (∑ s, J a s * pform A s x) = 0 := by
    intro x
    have h0 := hPQ x
    have h1 := hPQ ((1 : ℝ) • e + x)
    simp_rw [hp_shift, hq_shift, one_mul, mul_add, Finset.sum_add_distrib] at h1
    linarith
  have hJ_quad_skew : ∀ y : Fin 10 → ℝ, ∑ a, ∑ s, J a s * y a * y s = 0 := by
    intro y
    by_cases hy0 : ∑ s, y s * y s = 0
    · have hy : ∀ s, y s = 0 := fun s => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg _).1 hy0 s (Finset.mem_univ s))
      simp [hy]
    · have hypos : 0 < ∑ s, y s * y s :=
        lt_of_le_of_ne (Finset.sum_nonneg fun s _ => mul_self_nonneg _) (Ne.symm hy0)
      set r := Real.sqrt (∑ s, y s * y s)
      have hr2 : r ^ 2 = ∑ s, y s * y s := Real.sq_sqrt hypos.le
      set yu : Fin 10 → ℝ := r⁻¹ • y
      have hyu : ∑ s, yu s * yu s = 1 := by
        have : ∑ s, (r⁻¹ * y s) * (r⁻¹ * y s) = (r ^ 2)⁻¹ * ∑ s, y s * y s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        simp only [yu, Pi.smul_apply, smul_eq_mul, this, hr2, inv_mul_cancel₀ hypos.ne']
      obtain ⟨x, _, hpx⟩ := exists_unit_p_eq A hAT hAy3 hATr hAy2Tr e hAe yu hyu
      have h := hPQ_c1 x
      simp_rw [hpx] at h
      have hsc : ∑ a, ∑ s, J a s * y a * y s = r ^ 2 * ∑ a, yu a * ∑ s, J a s * yu s := by
        simp only [yu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
        have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hypos).ne'
        field_simp [hr0]
      rw [hsc, h, mul_zero]
  have hJT : J.transpose = -J := by
    have hsym : (J + J.transpose).transpose = J + J.transpose := by
      simp [Matrix.transpose_add, add_comm]
    have hq0 : ∀ y : Fin 10 → ℝ, ∑ a, ∑ s, (J + J.transpose) a s * y a * y s =
        ∑ a, ∑ s, (0 : Matrix (Fin 10) (Fin 10) ℝ) a s * y a * y s := by
      intro y
      have hsw : ∑ a, ∑ s, J s a * y a * y s = ∑ a, ∑ s, J a s * y a * y s := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
      have hexp : ∑ a, ∑ s, (J a s + J s a) * y a * y s =
          (∑ a, ∑ s, J a s * y a * y s) + ∑ a, ∑ s, J s a * y a * y s := by
        simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hexp, hsw, hJ_quad_skew y, add_zero]
    have hsum0 := symm_mat_eq_of_quad hsym (by simp) hq0
    ext a s; have h := congrFun (congrFun hsum0 a) s
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply, Matrix.neg_apply] at h ⊢; linarith
  have hJ_norm : ∀ y : Fin 10 → ℝ, ∑ a, (∑ s, J a s * y s) ^ 2 = ∑ s, y s * y s := by
    intro y
    by_cases hy0 : ∑ s, y s * y s = 0
    · have hy : ∀ s, y s = 0 := fun s => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg _).1 hy0 s (Finset.mem_univ s))
      simp [hy]
    · have hypos : 0 < ∑ s, y s * y s :=
        lt_of_le_of_ne (Finset.sum_nonneg fun s _ => mul_self_nonneg _) (Ne.symm hy0)
      set r := Real.sqrt (∑ s, y s * y s)
      have hr2 : r ^ 2 = ∑ s, y s * y s := Real.sq_sqrt hypos.le
      set yu : Fin 10 → ℝ := r⁻¹ • y
      have hyu : ∑ s, yu s * yu s = 1 := by
        have : ∑ s, (r⁻¹ * y s) * (r⁻¹ * y s) = (r ^ 2)⁻¹ * ∑ s, y s * y s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        simp only [yu, Pi.smul_apply, smul_eq_mul, this, hr2, inv_mul_cancel₀ hypos.ne']
      obtain ⟨x, hxe, hpx⟩ := exists_unit_p_eq A hAT hAy3 hATr hAy2Tr e hAe yu hyu
      have h := (h06_split x hxe).1
      simp_rw [hpx] at h
      have hL : ∑ a, (∑ s, J a s * y s) ^ 2 = r ^ 2 * ∑ a, (∑ s, J a s * yu s) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        have hin : ∑ s, J a s * y s = r * ∑ s, J a s * yu s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
          simp only [yu, Pi.smul_apply, smul_eq_mul]
          have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hypos).ne'
          field_simp [hr0]
        rw [hin]; ring
      have hR : ∑ s, yu s ^ 2 = 1 := by simpa only [sq] using hyu
      rw [hL, h, hR, mul_one, hr2]
  have hJTJ : J.transpose * J = 1 := by
    refine symm_mat_eq_of_quad (by simp [Matrix.transpose_mul]) (by simp) fun y => ?_
    have hL : ∑ i, ∑ j, (J.transpose * J) i j * y i * y j = ∑ a, (∑ s, J a s * y s) ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hR : ∑ i, ∑ j, (1 : Matrix (Fin 10) (Fin 10) ℝ) i j * y i * y j = ∑ s, y s * y s := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]; simp
    rw [hL, hR, hJ_norm y]
  have hJ2 : J * J = -1 := by
    have h := hJTJ; rw [hJT, Matrix.neg_mul] at h
    ext a s; have hij := congrFun (congrFun h a) s
    simp only [Matrix.neg_apply, Matrix.one_apply] at hij ⊢; linarith
  exact ⟨hJT, hJ2, hp_shift, hq_shift, fun x hxe => (h06_split x hxe).2⟩

private lemma extract_hg_shift
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (e : Fin 21 → ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hQ1 : ∀ a i j k, Q a i j k = Q a j i k) (hQ2 : ∀ a i j k, Q a i j k = Q a i k j)
    (hJT : J.transpose = -J)
    (hq_shift : ∀ (a : Fin 10) (c : ℝ) (x : Fin 21 → ℝ), qform Q a (c • e + x) = c * (∑ s, J a s * pform A s x) + qform Q a x)
    (y : Fin 10 → ℝ) (c : ℝ) (x : Fin 21 → ℝ) (i : Fin 21) :
    (∑ a, y a * gqform Q a (c • e + x) i) =
      (∑ a, y a * gqform Q a x i) - 2 * c * (Ay_of A (J.mulVec y)).mulVec x i := by
  have hMT : ∀ z : Fin 10 → ℝ, (Ay_of A z).transpose = Ay_of A z := fun z => by
    simp only [Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hqy_shift : ∀ w : Fin 21 → ℝ,
      (∑ a, y a * qform Q a (c • e + w)) =
        -c * (∑ a, ∑ b, Ay_of A (J.mulVec y) a b * w a * w b) + ∑ a, y a * qform Q a w := by
    intro w
    simp_rw [hq_shift, mul_add, Finset.sum_add_distrib]
    congr 1
    have hJsk : ∀ a s, J a s = -J s a := fun a s => by
      have h := congrFun (congrFun hJT s) a; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact h
    have h1 : ∑ a, y a * (c * ∑ s, J a s * pform A s w) =
        -c * ∑ s, (J.mulVec y s) * pform A s w := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hJsk a s]; ring
    have h2 : ∑ s, (J.mulVec y s) * pform A s w = ∑ a, ∑ b, Ay_of A (J.mulVec y) a b * w a * w b := by
      simp only [pform, Ay_of, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2]
  set Qy : Fin 21 → Fin 21 → Fin 21 → ℝ := fun a b d => ∑ s, y s * Q s a b d
  have hQy1 : ∀ a b d, Qy a b d = Qy b a d := fun a b d =>
    Finset.sum_congr rfl fun s _ => by rw [hQ1]
  have hQy2 : ∀ a b d, Qy a b d = Qy a d b := fun a b d =>
    Finset.sum_congr rfl fun s _ => by rw [hQ2]
  have hQy_q : ∀ w : Fin 21 → ℝ, ∑ s, y s * qform Q s w = ∑ a, ∑ b, ∑ d, Qy a b d * w a * w b * w d := fun w => by
    simp only [qform, Qy, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  have hQy_g : ∀ w h : Fin 21 → ℝ,
      3 * ∑ a, ∑ b, ∑ d, Qy a b d * h a * w b * w d = ∑ k, (∑ s, y s * gqform Q s w k) * h k := fun w h => by
    simp only [gqform, Qy, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun d _ => by ring
  set ei : Fin 21 → ℝ := Pi.single i 1
  set B := Ay_of A (J.mulVec y)
  have hBT : B.transpose = B := hMT (J.mulVec y)
  have hquad_exp : ∀ t : ℝ, ∑ a, ∑ b, B a b * (x + t • ei) a * (x + t • ei) b =
      (∑ a, ∑ b, B a b * x a * x b) + 2 * t * (B.mulVec x i) + t ^ 2 * (∑ a, ∑ b, B a b * ei a * ei b) := by
    intro t
    have hsw : ∑ a, ∑ b, B a b * ei a * x b = B.mulVec x i := by
      simp only [ei, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
      refine Finset.sum_congr rfl fun b _ => by simp
    have hsw2 : ∑ a, ∑ b, B a b * x a * ei b = B.mulVec x i := by
      rw [Finset.sum_comm, ← hsw]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : B b a = B a b := congrFun (congrFun hBT a) b; rw [hba]; ring
    have hexp : ∑ a, ∑ b, B a b * (x + t • ei) a * (x + t • ei) b =
        (∑ a, ∑ b, B a b * x a * x b) +
        t * ((∑ a, ∑ b, B a b * ei a * x b) + (∑ a, ∑ b, B a b * x a * ei b)) +
        t ^ 2 * (∑ a, ∑ b, B a b * ei a * ei b) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hexp, hsw, hsw2]; ring
  have hQy_g_i : ∀ w : Fin 21 → ℝ,
      3 * ∑ a, ∑ b, ∑ d, Qy a b d * ei a * w b * w d = ∑ s, y s * gqform Q s w i := fun w => by
    have h := hQy_g w ei
    have hrhs : ∑ k, (∑ s, y s * gqform Q s w k) * ei k = ∑ s, y s * gqform Q s w i := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [ei, Pi.single_eq_of_ne hk]) (by simp)]
      simp [ei]
    rw [h, hrhs]
  have hpoly : ∀ t : ℝ,
      ((∑ a, y a * qform Q a (c • e + x)) + c * (∑ a, ∑ b, B a b * x a * x b) - ∑ a, y a * qform Q a x) +
      ((∑ a, y a * gqform Q a (c • e + x) i) - (∑ a, y a * gqform Q a x i) + 2 * c * B.mulVec x i) * t +
      (3 * (∑ a, ∑ b, ∑ d, Qy a b d * ei a * ei b * (c • e + x) d) -
        3 * (∑ a, ∑ b, ∑ d, Qy a b d * ei a * ei b * x d) + c * (∑ a, ∑ b, B a b * ei a * ei b)) * t ^ 2 +
      ((∑ a, ∑ b, ∑ d, Qy a b d * ei a * ei b * ei d) - (∑ a, ∑ b, ∑ d, Qy a b d * ei a * ei b * ei d)) * t ^ 3 = 0 := by
    intro t
    have h1 := hqy_shift (x + t • ei)
    have hadd : c • e + (x + t • ei) = (c • e + x) + t • ei := by ext k; simp; ring
    rw [hadd, hQy_q, hQy_q, symm3_add_smul hQy1 hQy2 (c • e + x) ei t,
      symm3_add_smul hQy1 hQy2 x ei t] at h1
    rw [← hQy_q (c • e + x), ← hQy_q x, ← hQy_q ei] at h1
    have hg1 : 3 * t * ∑ a, ∑ b, ∑ d, Qy a b d * ei a * (c • e + x) b * (c • e + x) d =
        t * ∑ a, y a * gqform Q a (c • e + x) i := by
      have := congrArg (t * ·) (hQy_g_i (c • e + x)); linarith
    have hg2 : 3 * t * ∑ a, ∑ b, ∑ d, Qy a b d * ei a * x b * x d =
        t * ∑ a, y a * gqform Q a x i := by
      have := congrArg (t * ·) (hQy_g_i x); linarith
    have hq := hquad_exp t
    change _ = -c * (∑ a, ∑ b, B a b * (x + t • ei) a * (x + t • ei) b) + _ at h1
    rw [hg1, hg2, hq] at h1; linarith
  linarith [(poly3_zero hpoly).2.1]

private lemma extract_hanti
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (e : Fin 21 → ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ)
    (hAT : ∀ s, (A s).transpose = A s) (hAe : ∀ s, (A s).mulVec e = 0)
    (hOT2 : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ),
      ∑ i, (Ay_of A y).mulVec x i * (∑ a, y a * gqform Q a x i) = 0)
    (hg_shift : ∀ (y : Fin 10 → ℝ) (c : ℝ) (x : Fin 21 → ℝ) (i : Fin 21),
      (∑ a, y a * gqform Q a (c • e + x) i) =
        (∑ a, y a * gqform Q a x i) - 2 * c * (Ay_of A (J.mulVec y)).mulVec x i)
    (y : Fin 10 → ℝ) :
    Ay_of A y * Ay_of A (J.mulVec y) + Ay_of A (J.mulVec y) * Ay_of A y = 0 := by
  have hMT : ∀ z : Fin 10 → ℝ, (Ay_of A z).transpose = Ay_of A z := fun z => by
    simp only [Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hM_shift : ∀ (z : Fin 10 → ℝ) (c : ℝ) (x : Fin 21 → ℝ),
      (Ay_of A z).mulVec (c • e + x) = (Ay_of A z).mulVec x := fun z c x => by
    simp only [Ay_of, Matrix.sum_mulVec, Matrix.smul_mulVec]
    exact Finset.sum_congr rfl fun s _ => by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAe s, smul_zero, zero_add]
  have hsym : (Ay_of A y * Ay_of A (J.mulVec y) + Ay_of A (J.mulVec y) * Ay_of A y).transpose =
      Ay_of A y * Ay_of A (J.mulVec y) + Ay_of A (J.mulVec y) * Ay_of A y := by
    simp [Matrix.transpose_add, Matrix.transpose_mul, hMT, add_comm]
  refine symm_mat_eq_of_quad hsym (by simp) fun x => ?_
  have h0 := hOT2 y x
  have h1 := hOT2 y ((1 : ℝ) • e + x)
  have h1' : ∑ i, (Ay_of A y).mulVec x i * ((∑ a, y a * gqform Q a x i) - 2 * 1 * (Ay_of A (J.mulVec y)).mulVec x i) = 0 := by
    rw [← h1]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hM_shift y 1 x, hg_shift y 1 x i]
  have hdot0 : ∑ i, (Ay_of A y).mulVec x i * (Ay_of A (J.mulVec y)).mulVec x i = 0 := by
    have hsub : ∑ i, (Ay_of A y).mulVec x i * ((∑ a, y a * gqform Q a x i) - 2 * 1 * (Ay_of A (J.mulVec y)).mulVec x i) =
        (∑ i, (Ay_of A y).mulVec x i * (∑ a, y a * gqform Q a x i)) -
        2 * ∑ i, (Ay_of A y).mulVec x i * (Ay_of A (J.mulVec y)).mulVec x i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub] at h1'; linarith
  have hL : ∑ i, ∑ j, (Ay_of A y * Ay_of A (J.mulVec y) + Ay_of A (J.mulVec y) * Ay_of A y) i j * x i * x j =
      2 * ∑ i, (Ay_of A y).mulVec x i * (Ay_of A (J.mulVec y)).mulVec x i := by
    have e1 : ∑ i, ∑ j, (Ay_of A y * Ay_of A (J.mulVec y)) i j * x i * x j =
        ∑ i, (Ay_of A y).mulVec x i * (Ay_of A (J.mulVec y)).mulVec x i := by
      rw [dot_mulVec_symm (hMT y) x ((Ay_of A (J.mulVec y)).mulVec x), Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, ∑ j, (Ay_of A (J.mulVec y) * Ay_of A y) i j * x i * x j =
        ∑ i, (Ay_of A y).mulVec x i * (Ay_of A (J.mulVec y)).mulVec x i := by
      rw [← e1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hT : (Ay_of A (J.mulVec y) * Ay_of A y) j i = (Ay_of A y * Ay_of A (J.mulVec y)) i j := by
        have := congrFun (congrFun (Matrix.transpose_mul (Ay_of A y) (Ay_of A (J.mulVec y))) j) i
        simp only [Matrix.transpose_apply, hMT] at this; exact this.symm
      rw [hT]; ring
    have hexp : ∑ i, ∑ j, (Ay_of A y * Ay_of A (J.mulVec y) + Ay_of A (J.mulVec y) * Ay_of A y) i j * x i * x j =
        (∑ i, ∑ j, (Ay_of A y * Ay_of A (J.mulVec y)) i j * x i * x j) +
        (∑ i, ∑ j, (Ay_of A (J.mulVec y) * Ay_of A y) i j * x i * x j) := by
      simp only [Matrix.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, e1, e2]; ring
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [hL, hdot0, mul_zero]

private lemma extract_hOT42_hsq
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (e : Fin 21 → ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (he1 : ∑ i, e i * e i = 1) (hAe : ∀ s, (A s).mulVec e = 0)
    (hp_shift : ∀ (s : Fin 10) (c : ℝ) (x : Fin 21 → ℝ), pform A s (c • e + x) = pform A s x)
    (hg_shift : ∀ (y : Fin 10 → ℝ) (c : ℝ) (x : Fin 21 → ℝ) (i : Fin 21),
      (∑ a, y a * gqform Q a (c • e + x) i) =
        (∑ a, y a * gqform Q a x i) - 2 * c * (Ay_of A (J.mulVec y)).mulVec x i)
    (hOT42 : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ),
      (∑ s, y s * pform A s x) ^ 2 + (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
        3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
        4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (Ay_of A y * Ay_of A y).mulVec x i) -
        4 * (∑ i, x i * x i) * (∑ i, (Ay_of A y).mulVec x i ^ 2) +
        4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (Ay_of A y).mulVec x i) ^ 2) = 0) :
    (∀ y, Ay_of A y * Ay_of A y = Ay_of A (J.mulVec y) * Ay_of A (J.mulVec y)) ∧
    (∀ y x, ∑ i, e i * x i = 0 →
      ∑ i, (Ay_of A (J.mulVec y)).mulVec x i * (∑ a, y a * gqform Q a x i) = 0) := by
  have hMT : ∀ z : Fin 10 → ℝ, (Ay_of A z).transpose = Ay_of A z := fun z => by
    simp only [Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hA_shift : ∀ (s : Fin 10) (c : ℝ) (x : Fin 21 → ℝ),
      (A s).mulVec (c • e + x) = (A s).mulVec x := fun s c x => by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAe s, smul_zero, zero_add]
  have hM_shift : ∀ (z : Fin 10 → ℝ) (c : ℝ) (x : Fin 21 → ℝ),
      (Ay_of A z).mulVec (c • e + x) = (Ay_of A z).mulVec x := fun z c x => by
    simp only [Ay_of, Matrix.sum_mulVec, Matrix.smul_mulVec]
    exact Finset.sum_congr rfl fun s _ => by rw [hA_shift s c x]
  have hsplit : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ), ∑ i, e i * x i = 0 →
      (∑ i, (Ay_of A (J.mulVec y)).mulVec x i ^ 2 = ∑ i, (Ay_of A y).mulVec x i ^ 2) ∧
      (∑ i, (Ay_of A (J.mulVec y)).mulVec x i * (∑ a, y a * gqform Q a x i) = 0) := by
    intro y x hxe
    have hpoly : ∀ c : ℝ,
        ((∑ s, y s * pform A s x) ^ 2 + (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
          3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
          4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (Ay_of A y * Ay_of A y).mulVec x i) -
          4 * (∑ i, x i * x i) * (∑ i, (Ay_of A y).mulVec x i ^ 2) +
          4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (Ay_of A y).mulVec x i) ^ 2)) +
        (-4 * ∑ i, (Ay_of A (J.mulVec y)).mulVec x i * (∑ a, y a * gqform Q a x i)) * c +
        (4 * (∑ i, (Ay_of A (J.mulVec y)).mulVec x i ^ 2) - 4 * (∑ i, (Ay_of A y).mulVec x i ^ 2)) * c ^ 2 = 0 := by
      intro c
      have h := hOT42 y (c • e + x)
      have hAx_eq : ∀ s i, ∑ j, A s i j * (c • e + x) j = ∑ j, A s i j * x j := fun s i => by
        change (A s).mulVec (c • e + x) i = (A s).mulVec x i; rw [hA_shift s c x]
      have hM2_eq : (Ay_of A y * Ay_of A y).mulVec (c • e + x) = (Ay_of A y * Ay_of A y).mulVec x := by
        rw [← Matrix.mulVec_mulVec, hM_shift y c x, Matrix.mulVec_mulVec]
      have hnx_eq : ∑ i, (c • e + x) i * (c • e + x) i = c ^ 2 + ∑ i, x i * x i := by
        have hexp : ∑ i, (c * e i + x i) * (c * e i + x i) =
            c ^ 2 * (∑ i, e i * e i) + 2 * c * (∑ i, e i * x i) + ∑ i, x i * x i := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp, he1, hxe] using by ring
      have hg_sq : ∑ i, (∑ a, y a * gqform Q a (c • e + x) i) ^ 2 =
          (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
          (-4 * ∑ i, (Ay_of A (J.mulVec y)).mulVec x i * (∑ a, y a * gqform Q a x i)) * c +
          (4 * ∑ i, (Ay_of A (J.mulVec y)).mulVec x i ^ 2) * c ^ 2 := by
        simp_rw [hg_shift y c x]
        have e1 : (-4 * ∑ i, (Ay_of A (J.mulVec y)).mulVec x i * (∑ a, y a * gqform Q a x i)) * c =
            ∑ i, (-4 * ((Ay_of A (J.mulVec y)).mulVec x i * (∑ a, y a * gqform Q a x i))) * c := by
          rw [Finset.mul_sum, Finset.sum_mul]
        have e2 : (4 * ∑ i, (Ay_of A (J.mulVec y)).mulVec x i ^ 2) * c ^ 2 =
            ∑ i, (4 * (Ay_of A (J.mulVec y)).mulVec x i ^ 2) * c ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hg_sq, hnx_eq] at h
      simp_rw [hM2_eq, hM_shift y c x, hp_shift, hAx_eq] at h
      linarith
    obtain ⟨_, h1, h2⟩ := poly2_zero hpoly
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun y => ?_, fun y x hxe => (hsplit y x hxe).2⟩
  refine symm_mat_eq_of_quad (by simp [Matrix.transpose_mul, hMT]) (by simp [Matrix.transpose_mul, hMT]) fun x => ?_
  set c := ∑ i, e i * x i
  set xp : Fin 21 → ℝ := fun i => x i - c * e i
  have hxpe : ∑ i, e i * xp i = 0 := by
    simp only [xp, mul_sub, Finset.sum_sub_distrib]
    have : ∑ i, e i * (c * e i) = c * ∑ i, e i * e i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, he1]; dsimp only [c]; ring
  have hdec : x = c • e + xp := by ext i; simp [xp]
  have hquad_M : ∀ z : Fin 10 → ℝ,
      ∑ i, ∑ j, (Ay_of A z * Ay_of A z) i j * x i * x j = ∑ i, (Ay_of A z).mulVec xp i ^ 2 := fun z => by
    have h1 : ∑ i, ∑ j, (Ay_of A z * Ay_of A z) i j * x i * x j = ∑ i, (Ay_of A z).mulVec x i ^ 2 := by
      simp_rw [sq]; rw [dot_mulVec_symm (hMT z) x ((Ay_of A z).mulVec x), Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]; simp_rw [hdec, hM_shift z c xp]
  rw [hquad_M y, hquad_M (J.mulVec y), (hsplit y xp hxpe).1]

end Helpers

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  dsimp only [OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2]
  intro A Q v hAT hQ1 hQ2 hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv
  obtain ⟨e, he1, hAe⟩ := h1 A Q v hAT hQ1 hQ2 hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv
  set J : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun a s => ∑ i, v a s i * e i
  obtain ⟨hJT, hJ2, hp_shift, hq_shift, hJPQ⟩ :=
    extract_J_props A Q v e hAT hAy3 hATr hAy2Tr hPQ h06 hv he1 hAe
  have hg_shift := extract_hg_shift A Q e J hAT hQ1 hQ2 hJT hq_shift
  have hanti := extract_hanti A Q e J hAT hAe hOT2 hg_shift
  obtain ⟨hsq, hMJg⟩ := extract_hOT42_hsq A Q e J hAT he1 hAe hp_shift hg_shift hOT42
  set vp : Fin 10 → Fin 10 → (Fin 21 → ℝ) := fun a s i => v a s i - J a s * e i
  have hvp_e : ∀ a s, ∑ i, vp a s i * e i = 0 := fun a s => by
    simp only [vp, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ i, J a s * e i * e i = J a s * ∑ i, e i * e i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, he1, mul_one]; simp [J]
  have hvp_q : ∀ a x, ∑ i, e i * x i = 0 →
      qform Q a x = ∑ s, (∑ i, vp a s i * x i) * pform A s x := fun a x hxe => by
    change ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k = _
    rw [hv a x]
    refine Finset.sum_congr rfl fun s _ => congrArg (· * pform A s x) ?_
    simp only [vp, sub_mul, Finset.sum_sub_distrib]
    have h0 : ∑ i, J a s * e i * x i = 0 := by
      have : ∑ i, J a s * e i * x i = J a s * ∑ i, e i * x i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hxe, mul_zero]
    rw [h0, sub_zero]
  have hvp_Av : ∀ a s t, (A s).mulVec (vp a t) + (A t).mulVec (vp a s) = 0 := fun a s t => by
    have hsub : ∀ r u, (A r).mulVec (vp a u) = (A r).mulVec (v a u) := fun r u => by
      have : vp a u = v a u - J a u • e := by ext i; simp [vp]
      rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, hAe r, smul_zero, sub_zero]
    rw [hsub s t, hsub t s]; exact hAv a s t
  have hq_perp0 : ∀ a x, ∑ i, e i * x i = 0 → qform Q a x = 0 :=
    h2 A Q vp e J hAT hQ1 hQ2 hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 he1 hAe hJT hJ2
      hvp_e hvp_q hvp_Av hanti hsq hMJg hJPQ
  refine ⟨e, J, he1, hAe, hJT, hJ2, fun a x => ?_⟩
  set c := ∑ i, e i * x i
  set xp : Fin 21 → ℝ := fun i => x i - c * e i
  have hxpe : ∑ i, e i * xp i = 0 := by
    simp only [xp, mul_sub, Finset.sum_sub_distrib]
    have : ∑ i, e i * (c * e i) = c * ∑ i, e i * e i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, he1]; dsimp only [c]; ring
  have hdec : x = c • e + xp := by ext i; simp [xp]
  change qform Q a x = _
  conv_lhs => rw [hdec]
  rw [hq_shift a c xp, hq_perp0 a xp hxpe, add_zero]
  congr 1; refine Finset.sum_congr rfl fun s _ => congrArg (J a s * ·) ?_
  conv_rhs => rw [hdec]
  exact (hp_shift s c xp).symm

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

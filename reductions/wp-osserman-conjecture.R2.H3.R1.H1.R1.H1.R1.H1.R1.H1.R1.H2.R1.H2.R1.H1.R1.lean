import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Sub-reduction of common kernel existence for type (21, 10) in the 16-dim Osserman conjecture:
-- * H1: Existence of an anticommuting square-matching pair (y, z1) of orthogonal unit vectors in
--   R^10 with M(y) M(z1) + M(z1) M(y) = 0 and M(z1)^2 = M(y)^2.
-- * H2: Rank-1 off-diagonal block: for z orthogonal to y and z1, (M(y)^2 + M(y)) M(z) (M(y)^2 - M(y)) = 0.
-- * Proved here: from any such pair (y, z1) with vanishing off-diagonal blocks on {y, z1}^perp,
--   the 8 remaining shape operators define an isometric bilinear map R^8 x V_+(y) -> V_0(y) (dim 9).
--   Fixing a unit vector u1 in V_+(y) leaves a rank-1 residual projection Proj_e on V_0(y), giving
--   a unit vector e in V_0(y). Any unit u2 in V_+(y) orthogonal to u1 induces a skew-symmetric 8x8
--   matrix M and vector a in R^8 with M^T M + a a^T = I_8. If a != 0, then M a = 0 and |a| = 1,
--   producing a 7x7 skew-symmetric orthogonal matrix on a^perp, impossible since 7 is odd.
--   Hence a = 0, so P_+(y) M(z) e = 0, and by C(z)^T C(z) = D(z)^T D(z) we get A_s e = 0 for all s.
--
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators

/-- Existence of an anticommuting square-matching pair (y, z1) of orthogonal unit vectors in R^10
for type (21, 10) under the Ozeki-Takeuchi equations and ideal membership with A_s v_{a,t} + A_t v_{a,s} = 0. -/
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
    ∃ (y z1 : Fin 10 → ℝ),
      (∑ s, y s * y s = 1) ∧ (∑ s, z1 s * z1 s = 1) ∧ (∑ s, y s * z1 s = 0) ∧
      M y * M z1 + M z1 * M y = 0 ∧ M z1 * M z1 = M y * M y

/-- Vanishing of the (+,-) off-diagonal block P_+(y) M(z) P_-(y) for all z orthogonal to an
anticommuting square-matching pair (y, z1) in type (21, 10). -/
def H2 : Prop :=
  ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (v : Fin 10 → Fin 10 → (Fin 21 → ℝ)) (y z1 : Fin 10 → ℝ),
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
    (∑ s, y s * y s = 1) → (∑ s, z1 s * z1 s = 1) → (∑ s, y s * z1 s = 0) →
    M y * M z1 + M z1 * M y = 0 → M z1 * M z1 = M y * M y →
    ∀ z : Fin 10 → ℝ, (∑ s, y s * z s = 0) → (∑ s, z1 s * z s = 0) →
      (M y * M y + M y) * M z * (M y * M y - M y) = 0

section Helpers

private lemma poly3_zero {a0 a1 a2 a3 : ℝ}
    (h : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma dot_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M)
    (u v : Fin n → ℝ) :
    ∑ i, (M.mulVec u i) * v i = ∑ i, u i * (M.mulVec v i) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : M j i = M i j := congrFun (congrFun hM i) j; rw [hji]; ring

private lemma dot_idemp_sq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPT : P.transpose = P) (hPsq : P * P = P) (u : Fin n → ℝ) :
    ∑ i, (P.mulVec u i) * (P.mulVec u i) = ∑ i, u i * (P.mulVec u i) := by
  rw [dot_mulVec_symm hPT, Matrix.mulVec_mulVec, hPsq]

private lemma vec_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, x i * x i :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 =>
    hx (funext fun i => mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 h0.symm i (Finset.mem_univ i)))

private lemma eq_zero_of_sum_sq_zero {n : ℕ} {x : Fin n → ℝ}
    (h : ∑ i, x i * x i = 0) : x = 0 := by
  funext i
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 h i (Finset.mem_univ i))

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

private lemma eq_zero_of_symm_idemp_trace_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQT : Q.transpose = Q) (hQsq : Q * Q = Q) (hQtr : Q.trace = 0) : Q = 0 := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, Q i j * Q i j = 0 := by
    have htr : (Q * Q).trace = ∑ i : Fin n, ∑ j : Fin n, Q i j * Q i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : Q j i = Q i j := congrFun (congrFun hQT i) j; rw [hji]
    rw [← htr, hQsq, hQtr]
  ext i j
  have hi : ∑ k : Fin n, Q i k * Q i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _).1
      hsum i (Finset.mem_univ i)
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _).1 hi j (Finset.mem_univ j))

private lemma exists_unit_of_symm_idemp_trace_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPsq : P * P = P) (hPtr : 0 < P.trace) :
    ∃ u : Fin n → ℝ, (∑ i, u i * u i = 1) ∧ P.mulVec u = u := by
  have hPne : P ≠ 0 := by intro h0; rw [h0, Matrix.trace_zero] at hPtr; linarith
  have hex : ∃ i j : Fin n, P i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hPne (Matrix.ext hall)
  obtain ⟨i0, j0, hij0⟩ := hex
  set w : Fin n → ℝ := P.mulVec (Pi.single j0 1)
  have hwi0 : w i0 = P i0 j0 := by
    simp only [w, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j0 (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]; simp
  have hnw : 0 < ∑ i, w i * w i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => ?_
    have hi := mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0.symm i0 (Finset.mem_univ i0))
    rw [hwi0] at hi; exact hij0 hi
  set r := Real.sqrt (∑ i, w i * w i)
  have hr2 : r ^ 2 = ∑ i, w i * w i := Real.sq_sqrt hnw.le
  refine ⟨r⁻¹ • w, ?_, ?_⟩
  · have : ∑ i, (r⁻¹ * w i) * (r⁻¹ * w i) = (r ^ 2)⁻¹ * ∑ i, w i * w i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, this, hr2, inv_mul_cancel₀ hnw.ne']
  · simp only [w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPsq]

private lemma exists_orth_sending_e0 {n : ℕ} [NeZero n] {y : Fin n → ℝ} (hy : ∑ s, y s * y s = 1) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, R.transpose * R = 1 ∧ ∀ s, R s 0 = y s := by
  by_cases hye : y = Pi.single 0 1
  · refine ⟨1, by simp, fun s => ?_⟩
    rw [hye]; by_cases hs : s = 0 <;> simp [hs, Matrix.one_apply]
  · set e0 : Fin n → ℝ := Pi.single 0 1
    set w : Fin n → ℝ := y - e0
    have hnw_pos : 0 < ∑ s, w s * w s := vec_pos_of_ne_zero (sub_ne_zero.2 hye)
    set nw := ∑ s, w s * w s
    set R : Matrix (Fin n) (Fin n) ℝ := 1 - (2 / nw) • Matrix.vecMulVec w w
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
    have h1 : (if s = 0 then (1 : ℝ) else 0) = (Pi.single 0 (1 : ℝ) : Fin n → ℝ) s := by
      by_cases hs : s = 0 <;> simp [hs]
    rw [h1]; simp only [Pi.single_eq_same]
    field_simp [hnw_pos.ne']; rw [hnw_eq]; ring

private lemma exists_orth10_sending_e0_e1 {y z1 : Fin 10 → ℝ}
    (hy : ∑ s, y s * y s = 1) (hz1 : ∑ s, z1 s * z1 s = 1) (hyz1 : ∑ s, y s * z1 s = 0) :
    ∃ R : Matrix (Fin 10) (Fin 10) ℝ, R.transpose * R = 1 ∧ (∀ s, R s 0 = y s) ∧ (∀ s, R s 1 = z1 s) := by
  obtain ⟨R1, hR1, hR10⟩ := exists_orth_sending_e0 hy
  have hR1' : R1 * R1.transpose = 1 := mul_eq_one_comm.1 hR1
  set u : Fin 10 → ℝ := R1.transpose.mulVec z1
  have hu0 : u 0 = 0 := by
    simp only [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have : ∑ s, R1 s 0 * z1 s = ∑ s, y s * z1 s := Finset.sum_congr rfl fun s _ => by rw [hR10 s]
    rw [this, hyz1]
  have hunorm : ∑ k : Fin 10, u k * u k = 1 := by
    have h1 : ∑ k : Fin 10, u k * u k = ∑ s, z1 s * (R1 * R1.transpose).mulVec z1 s := by
      have hL : ∑ k : Fin 10, u k * u k = ∑ k, ∑ s, ∑ t, R1 s k * z1 s * (R1 t k * z1 t) := by
        simp only [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_comm]
      have hR : ∑ s, z1 s * (R1 * R1.transpose).mulVec z1 s =
          ∑ s, ∑ t, ∑ k, z1 s * (R1 s k * R1 t k * z1 t) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hR1', Matrix.one_mulVec, hz1]
  set w : Fin 9 → ℝ := fun i => u i.succ
  have hwnorm : ∑ i : Fin 9, w i * w i = 1 := by
    rw [Fin.sum_univ_succ] at hunorm
    simp only [hu0, zero_mul, zero_add] at hunorm
    exact hunorm
  obtain ⟨R2', hR2', hR2'0⟩ := exists_orth_sending_e0 hwnorm
  let R2 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => R2' i' j') j) i
  have hR2_00 : R2 0 0 = 1 := by simp [R2]
  have hR2_0s : ∀ j : Fin 9, R2 0 j.succ = 0 := fun j => by simp [R2]
  have hR2_s0 : ∀ i : Fin 9, R2 i.succ 0 = 0 := fun i => by simp [R2]
  have hR2_ss : ∀ i j : Fin 9, R2 i.succ j.succ = R2' i j := fun i j => by simp [R2]
  have hR2orth : R2.transpose * R2 = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply, Matrix.one_apply_eq,
          hR2_00, hR2_s0, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply, Matrix.one_apply,
          hR2_00, hR2_0s, hR2_s0, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
          (Fin.succ_ne_zero j').symm, ite_false]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply, Matrix.one_apply,
          hR2_00, hR2_0s, hR2_s0, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
          Fin.succ_ne_zero i', ite_false]
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply, Matrix.one_apply,
          hR2_0s, hR2_ss, zero_mul, zero_add, Fin.succ_inj]
        have h := congrFun (congrFun hR2' i') j'
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  refine ⟨R1 * R2, ?_, fun s => ?_, fun s => ?_⟩
  · calc (R1 * R2).transpose * (R1 * R2)
        = R2.transpose * (R1.transpose * R1) * R2 := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR1, Matrix.mul_one, hR2orth]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [hR2_00, hR2_s0, mul_one, mul_zero, Finset.sum_const_zero, add_zero, hR10 s]
  · have h1 : (R1 * R2) s 1 = ∑ k : Fin 10, R1 s k * u k := by
      conv_lhs => rw [Matrix.mul_apply, Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      have h10 : (1 : Fin 10) = (0 : Fin 9).succ := rfl
      rw [h10, hR2_0s, hu0]
      simp only [mul_zero, zero_add]
      exact Finset.sum_congr rfl fun i _ => by rw [hR2_ss, hR2'0 i]
    rw [h1]
    have h2 : ∑ k : Fin 10, R1 s k * u k = (R1 * R1.transpose).mulVec z1 s := by
      rw [← Matrix.mulVec_mulVec]; rfl
    rw [h2, hR1', Matrix.one_mulVec]

private lemma no_skew_orth_odd7 {N : Matrix (Fin 7) (Fin 7) ℝ}
    (hNT : N.transpose = -N) (hNN : N.transpose * N = 1) : False := by
  have h1 : N.det = -N.det := by
    calc N.det = N.transpose.det := (Matrix.det_transpose N).symm
      _ = (-N).det := by rw [hNT]
      _ = (-1 : ℝ) ^ Fintype.card (Fin 7) * N.det := Matrix.det_neg N
      _ = -N.det := by rw [Fintype.card_fin]; ring
  have h0 : N.det = 0 := by linarith
  have h2 : N.det * N.det = 1 := by
    calc N.det * N.det = N.transpose.det * N.det := by rw [Matrix.det_transpose]
      _ = (N.transpose * N).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin 7) (Fin 7) ℝ).det := by rw [hNN]
      _ = 1 := Matrix.det_one
  rw [h0] at h2; norm_num at h2

private lemma skew_rank1_pert_zero {M : Matrix (Fin 8) (Fin 8) ℝ} {a : Fin 8 → ℝ}
    (hMT : M.transpose = -M) (hMM : M.transpose * M + Matrix.vecMulVec a a = 1) : a = 0 := by
  by_contra ha
  have hna_pos : 0 < ∑ t, a t * a t := vec_pos_of_ne_zero ha
  set na := ∑ t, a t * a t
  have hM2 : M * M = Matrix.vecMulVec a a - 1 := by
    rw [hMT, Matrix.neg_mul] at hMM
    ext i j; have h := congrFun (congrFun hMM i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply] at h ⊢; linarith
  have hsk : ∀ i j, M j i = -M i j := fun i j => by
    have h := congrFun (congrFun hMT i) j; simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have haMa : ∑ t, a t * M.mulVec a t = 0 := by
    have hsw : ∑ t, a t * M.mulVec a t = -∑ t, a t * M.mulVec a t := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsk i j]; ring
    linarith
  have hM2a : (M * M).mulVec a = (na - 1) • a := by
    rw [hM2, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i; simp only [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, na]
    have : ∑ j, a i * a j * a j = a i * ∑ j, a j * a j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hM2Ma_1 : (M * M).mulVec (M.mulVec a) = -(M.mulVec a) := by
    rw [hM2, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i; simp only [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.neg_apply]
    have : ∑ j, a i * a j * (∑ k, M j k * a k) = a i * ∑ j, a j * M.mulVec a j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [Matrix.mulVec, dotProduct]; ring
    rw [this, haMa, mul_zero, zero_sub]
  have hM2Ma_2 : (M * M).mulVec (M.mulVec a) = (na - 1) • M.mulVec a := by
    calc (M * M).mulVec (M.mulVec a) = ((M * M) * M).mulVec a := by rw [Matrix.mulVec_mulVec]
      _ = (M * (M * M)).mulVec a := by rw [Matrix.mul_assoc]
      _ = M.mulVec ((M * M).mulVec a) := by rw [← Matrix.mulVec_mulVec]
      _ = (na - 1) • M.mulVec a := by rw [hM2a, Matrix.mulVec_smul]
  have hMa0 : M.mulVec a = 0 := by
    ext i
    have h1 := congrFun hM2Ma_1 i; have h2 := congrFun hM2Ma_2 i
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    have h3 : na * M.mulVec a i = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left hna_pos.ne'
  have hna1 : na = 1 := by
    have h0 : (M * M).mulVec a = 0 := by rw [← Matrix.mulVec_mulVec, hMa0, Matrix.mulVec_zero]
    rw [h0] at hM2a
    by_contra hne
    exact ha (by ext i; have h := congrFun hM2a i; simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h
                 exact (mul_eq_zero.1 h.symm).resolve_left (sub_ne_zero.2 hne))
  obtain ⟨H, hHorth, hH0⟩ := exists_orth_sending_e0 (y := a) hna1
  set M' : Matrix (Fin 8) (Fin 8) ℝ := H.transpose * M * H
  have hM'T : M'.transpose = -M' := by
    simp only [M', Matrix.transpose_mul, Matrix.transpose_transpose, hMT, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hM'0 : ∀ i : Fin 8, M' i 0 = 0 := by
    intro i
    have h1 : M' i 0 = ∑ k, H k i * M.mulVec a k := by
      simp only [M', Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hH0 l]; ring
    rw [h1, hMa0]; simp
  have hM'0_row : ∀ j : Fin 8, M' 0 j = 0 := by
    intro j
    have h := congrFun (congrFun hM'T j) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply, hM'0 j, neg_zero] at h
    exact h
  have hM'M' : M'.transpose * M' = 1 - Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
    have hH' : H * H.transpose = 1 := mul_eq_one_comm.1 hHorth
    have h1 : M'.transpose * M' = H.transpose * (M.transpose * M) * H := by
      simp only [M', Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have : H.transpose * M.transpose * (H * H.transpose) * M * H = H.transpose * M.transpose * M * H := by
        rw [hH', Matrix.mul_one]
      simpa only [Matrix.mul_assoc] using this
    have h2 : M.transpose * M = 1 - Matrix.vecMulVec a a := by
      ext i j; have h := congrFun (congrFun hMM i) j; simp only [Matrix.add_apply, Matrix.sub_apply] at h ⊢; linarith
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hHorth]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.single_apply]
    have hc : ∀ k : Fin 8, ∑ l, H l k * a l = if k = 0 then 1 else 0 := fun k => by
      have h := congrFun (congrFun hHorth k) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      rw [← h]; refine Finset.sum_congr rfl fun l _ => by rw [hH0 l]
    have hL : ∑ l, (∑ k, H k i * (a k * a l)) * H l j =
        (∑ k, H k i * a k) * (∑ l, H l j * a l) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hc i, hc j]
  let N : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun i j => M' i.succ j.succ
  have hNT : N.transpose = -N := by
    ext i j; have h := congrFun (congrFun hM'T i.succ) j.succ
    simpa only [N, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] using h
  have hNN : N.transpose * N = 1 := by
    ext i j
    have h := congrFun (congrFun hM'M' i.succ) j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.single_apply, Fin.succ_ne_zero, ite_false, mul_zero, sub_zero,
      Fin.succ_inj, hM'0_row, zero_mul, zero_add] at h
    simpa only [N, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using h
  exact no_skew_orth_odd7 hNT hNN

private def Ay_of (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (y : Fin 10 → ℝ) : Matrix (Fin 21) (Fin 21) ℝ :=
  ∑ s, y s • A s

private structure SpecProj21 (A0 : Matrix (Fin 21) (Fin 21) ℝ) where
  Pp : Matrix (Fin 21) (Fin 21) ℝ
  Pm : Matrix (Fin 21) (Fin 21) ℝ
  P0 : Matrix (Fin 21) (Fin 21) ℝ
  hPpT : Pp.transpose = Pp
  hPmT : Pm.transpose = Pm
  hP0T : P0.transpose = P0
  hPp_sq : Pp * Pp = Pp
  hPm_sq : Pm * Pm = Pm
  hP0_sq : P0 * P0 = P0
  hPpm : Pp * Pm = 0
  hPmp : Pm * Pp = 0
  hPp0 : Pp * P0 = 0
  hP0p : P0 * Pp = 0
  hPm0 : Pm * P0 = 0
  hP0m : P0 * Pm = 0
  hPsum : Pp + Pm + P0 = 1
  hA0_eq : A0 = Pp - Pm
  hA02_eq : A0 * A0 = Pp + Pm
  hA0Pp : A0 * Pp = Pp
  hPpA0 : Pp * A0 = Pp
  hA0Pm : A0 * Pm = -Pm
  hPmA0 : Pm * A0 = -Pm
  hA0P0 : A0 * P0 = 0
  hP0A0 : P0 * A0 = 0
  hPpTr : Pp.trace = 6
  hP0Tr : P0.trace = 9

private noncomputable def mkSpecProj21 {A0 : Matrix (Fin 21) (Fin 21) ℝ}
    (hA0T : A0.transpose = A0) (hA03 : A0 * A0 * A0 = A0)
    (hA0Tr : A0.trace = 0) (hA02Tr : (A0 * A0).trace = 12) : SpecProj21 A0 := by
  have hA03' : A0 * (A0 * A0) = A0 := by rw [← Matrix.mul_assoc, hA03]
  have hA04 : A0 * A0 * (A0 * A0) = A0 * A0 := by
    calc A0 * A0 * (A0 * A0) = (A0 * A0 * A0) * A0 := by simp only [Matrix.mul_assoc]
      _ = A0 * A0 := by rw [hA03]
  let Pp : Matrix (Fin 21) (Fin 21) ℝ := (1 / 2 : ℝ) • (A0 * A0 + A0)
  let Pm : Matrix (Fin 21) (Fin 21) ℝ := (1 / 2 : ℝ) • (A0 * A0 - A0)
  let P0 : Matrix (Fin 21) (Fin 21) ℝ := 1 - A0 * A0
  exact
    { Pp := Pp, Pm := Pm, P0 := P0
      hPpT := by simp [Pp, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, hA0T]
      hPmT := by simp [Pm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hA0T]
      hP0T := by simp [P0, Matrix.transpose_sub, Matrix.transpose_mul, hA0T]
      hPp_sq := by
        simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hA04, hA03', hA03]
        ext i j; simp; ring
      hPm_sq := by
        simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hA04, hA03', hA03]
        ext i j; simp; ring
      hP0_sq := by
        simp only [P0, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA04]
        ext i j; simp
      hPpm := by
        simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, hA04, hA03', hA03]
        ext i j; simp; ring
      hPmp := by
        simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, hA04, hA03', hA03]
        ext i j; simp; ring
      hPp0 := by
        simp only [Pp, P0, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, hA04, hA03']
        ext i j; simp
      hP0p := by
        simp only [Pp, P0, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hA04, hA03]
        ext i j; simp
      hPm0 := by
        simp only [Pm, P0, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hA04, hA03']
        ext i j; simp
      hP0m := by
        simp only [Pm, P0, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hA04, hA03]
        ext i j; simp
      hPsum := by ext i j; simp [Pp, Pm, P0]; ring
      hA0_eq := by ext i j; simp [Pp, Pm]; ring
      hA02_eq := by ext i j; simp [Pp, Pm]; ring
      hA0Pp := by simp only [Pp, Matrix.mul_smul, Matrix.mul_add, hA03']; ext i j; simp; ring
      hPpA0 := by simp only [Pp, Matrix.smul_mul, Matrix.add_mul, hA03]; ext i j; simp; ring
      hA0Pm := by simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, hA03']; ext i j; simp; ring
      hPmA0 := by simp only [Pm, Matrix.smul_mul, Matrix.sub_mul, hA03]; ext i j; simp; ring
      hA0P0 := by simp only [P0, Matrix.mul_sub, Matrix.mul_one, hA03']; ext i j; simp
      hP0A0 := by simp only [P0, Matrix.sub_mul, Matrix.one_mul, hA03]; ext i j; simp
      hPpTr := by simp only [Pp, Matrix.trace_smul, Matrix.trace_add, hA02Tr, hA0Tr, smul_eq_mul]; norm_num
      hP0Tr := by simp only [P0, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hA02Tr]; norm_num }

private lemma polar_blocks21
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (y : Fin 10 → ℝ) (hy : ∑ s, y s * y s = 1)
    (sp : SpecProj21 (Ay_of A y))
    (z : Fin 10 → ℝ) (hzy : ∑ s, y s * z s = 0) :
    let Az := Ay_of A z
    (sp.Pp * Az * sp.Pp = 0 ∧ sp.Pm * Az * sp.Pm = 0 ∧ sp.P0 * Az * sp.P0 = 0) ∧
    (∀ xp : Fin 21 → ℝ, sp.Pp.mulVec xp = xp →
      (∑ i, sp.Pm.mulVec (Az.mulVec xp) i ^ 2) +
      2 * (∑ i, sp.P0.mulVec (Az.mulVec xp) i ^ 2) = (∑ s, z s * z s) * ∑ i, xp i * xp i) ∧
    (∀ x0 : Fin 21 → ℝ, sp.P0.mulVec x0 = x0 →
      ∑ i, sp.Pp.mulVec (Az.mulVec x0) i ^ 2 = ∑ i, sp.Pm.mulVec (Az.mulVec x0) i ^ 2) := by
  intro Az
  let A0 := Ay_of A y
  have hAzT : Az.transpose = Az := by
    simp only [Az, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hlin : ∀ r : ℝ, Ay_of A (y + r • z) = A0 + r • Az := by
    intro r; ext i j
    simp only [A0, Az, Ay_of, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ => by ring
  have hnorm : ∀ r : ℝ, ∑ s, (y + r • z) s * (y + r • z) s = 1 + r ^ 2 * ∑ s, z s * z s := by
    intro r
    have hex : ∑ s, (y s + r * z s) * (y s + r * z s) =
        (∑ s, y s * y s) + 2 * r * (∑ s, y s * z s) + r ^ 2 * ∑ s, z s * z s := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, hy, hzy] using by ring
  have hpol : (A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0) = Az) ∧
      (A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0 = (∑ s, z s * z s) • A0) := by
    have hentry : ∀ i j : Fin 21,
        (A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0)) i j = Az i j ∧
        (A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0) i j = ((∑ s, z s * z s) • A0) i j := by
      intro i j
      have hpoly : ∀ r : ℝ,
          ((A0 * A0 * A0) i j - A0 i j) +
          ((A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0)) i j - Az i j) * r +
          ((A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0) i j - ((∑ s, z s * z s) • A0) i j) * r ^ 2 +
          ((Az * Az * Az) i j - ((∑ s, z s * z s) • Az) i j) * r ^ 3 = 0 := by
        intro r
        have h := congrFun (congrFun (hAy3 (y + r • z)) i) j
        rw [hlin r, hnorm r] at h
        have hex : (A0 + r • Az) * (A0 + r • Az) * (A0 + r • Az) =
            (A0 * A0 * A0) +
            r • (A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0)) +
            (r ^ 2) • (A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0) +
            (r ^ 3) • (Az * Az * Az) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc]
          ext a b; simp; ring
        rw [hex] at h
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢; linarith
      obtain ⟨_, c1, c2, _⟩ := poly3_zero hpoly
      exact ⟨by linarith, by linarith⟩
    exact ⟨by ext i j; exact (hentry i j).1, by ext i j; exact (hentry i j).2⟩
  have hpp : sp.Pp * Az * sp.Pp = 0 := by
    have h := congrArg (fun M => sp.Pp * M * sp.Pp) hpol.1
    have e1 : sp.Pp * (A0 * A0 * Az) * sp.Pp = sp.Pp * Az * sp.Pp := by
      calc sp.Pp * (A0 * A0 * Az) * sp.Pp = ((sp.Pp * A0) * A0) * Az * sp.Pp := by simp only [Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pp := by rw [sp.hPpA0, sp.hPpA0]
    have e2 : sp.Pp * (A0 * Az * A0) * sp.Pp = sp.Pp * Az * sp.Pp := by
      calc sp.Pp * (A0 * Az * A0) * sp.Pp = (sp.Pp * A0) * Az * (A0 * sp.Pp) := by simp only [Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pp := by rw [sp.hPpA0, sp.hA0Pp]
    have e3 : sp.Pp * (Az * (A0 * A0)) * sp.Pp = sp.Pp * Az * sp.Pp := by
      calc sp.Pp * (Az * (A0 * A0)) * sp.Pp = sp.Pp * Az * (A0 * (A0 * sp.Pp)) := by simp only [Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pp := by rw [sp.hA0Pp, sp.hA0Pp]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢; linarith
  have hmm : sp.Pm * Az * sp.Pm = 0 := by
    have h := congrArg (fun M => sp.Pm * M * sp.Pm) hpol.1
    have e1 : sp.Pm * (A0 * A0 * Az) * sp.Pm = sp.Pm * Az * sp.Pm := by
      calc sp.Pm * (A0 * A0 * Az) * sp.Pm = ((sp.Pm * A0) * A0) * Az * sp.Pm := by simp only [Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pm := by rw [sp.hPmA0, Matrix.neg_mul, sp.hPmA0, neg_neg]
    have e2 : sp.Pm * (A0 * Az * A0) * sp.Pm = sp.Pm * Az * sp.Pm := by
      calc sp.Pm * (A0 * Az * A0) * sp.Pm = (sp.Pm * A0) * Az * (A0 * sp.Pm) := by simp only [Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pm := by rw [sp.hPmA0, sp.hA0Pm]; simp
    have e3 : sp.Pm * (Az * (A0 * A0)) * sp.Pm = sp.Pm * Az * sp.Pm := by
      calc sp.Pm * (Az * (A0 * A0)) * sp.Pm = sp.Pm * Az * (A0 * (A0 * sp.Pm)) := by simp only [Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pm := by rw [sp.hA0Pm, Matrix.mul_neg, sp.hA0Pm, neg_neg]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢; linarith
  have h00 : sp.P0 * Az * sp.P0 = 0 := by
    have h := congrArg (fun M => sp.P0 * M * sp.P0) hpol.1
    have e1 : sp.P0 * (A0 * A0 * Az) * sp.P0 = 0 := by
      calc sp.P0 * (A0 * A0 * Az) * sp.P0 = (sp.P0 * A0) * A0 * Az * sp.P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hP0A0]; simp
    have e2 : sp.P0 * (A0 * Az * A0) * sp.P0 = 0 := by
      calc sp.P0 * (A0 * Az * A0) * sp.P0 = (sp.P0 * A0) * Az * A0 * sp.P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hP0A0]; simp
    have e3 : sp.P0 * (Az * (A0 * A0)) * sp.P0 = 0 := by
      calc sp.P0 * (Az * (A0 * A0)) * sp.P0 = sp.P0 * Az * A0 * (A0 * sp.P0) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hA0P0]; simp
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3, add_zero, add_zero] at h
    exact h.symm
  have hquad_PQP : ∀ (P Q : Matrix (Fin 21) (Fin 21) ℝ),
      P.transpose = P → Q.transpose = Q → Q * Q = Q →
      ∀ u : Fin 21 → ℝ, P.mulVec u = u →
      ∑ i, u i * (P * Az * Q * Az * P).mulVec u i = ∑ i, Q.mulVec (Az.mulVec u) i ^ 2 := by
    intro P Q hPT hQT hQsq u hu
    have hmv : (P * Az * Q * Az * P).mulVec u = P.mulVec (Az.mulVec (Q.mulVec (Az.mulVec u))) := by
      simp only [← Matrix.mulVec_mulVec, hu]
    rw [hmv]
    have h1 : ∑ i, u i * P.mulVec (Az.mulVec (Q.mulVec (Az.mulVec u))) i =
        ∑ i, u i * Az.mulVec (Q.mulVec (Az.mulVec u)) i := by
      rw [← dot_mulVec_symm hPT, hu]
    have h2 : ∑ i, u i * Az.mulVec (Q.mulVec (Az.mulVec u)) i =
        ∑ i, Az.mulVec u i * Q.mulVec (Az.mulVec u) i := by
      rw [← dot_mulVec_symm hAzT]
    have h3 : ∑ i, Az.mulVec u i * Q.mulVec (Az.mulVec u) i = ∑ i, Q.mulVec (Az.mulVec u) i ^ 2 := by
      simp_rw [sq]; exact (dot_idemp_sq hQT hQsq (Az.mulVec u)).symm
    rw [h1, h2, h3]
  refine ⟨⟨hpp, hmm, h00⟩, ?_, ?_⟩
  · intro xp hxp
    have h2 := congrArg (fun M => sp.Pp * M * sp.Pp) hpol.2
    have e1 : sp.Pp * (A0 * (Az * Az)) * sp.Pp = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
      calc sp.Pp * (A0 * (Az * Az)) * sp.Pp
          = (sp.Pp * A0) * Az * 1 * Az * sp.Pp := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = sp.Pp * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pp := by rw [sp.hPpA0, ← sp.hPsum]
        _ = (sp.Pp * Az * sp.Pp) * Az * sp.Pp + sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by rw [hpp]; simp
    have e3 : sp.Pp * ((Az * Az) * A0) * sp.Pp = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
      calc sp.Pp * ((Az * Az) * A0) * sp.Pp
          = sp.Pp * Az * 1 * Az * (A0 * sp.Pp) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = sp.Pp * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pp := by rw [sp.hA0Pp, ← sp.hPsum]
        _ = (sp.Pp * Az * sp.Pp) * Az * sp.Pp + sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by rw [hpp]; simp
    have emid : sp.Pp * (Az * A0 * Az) * sp.Pp = -(sp.Pp * Az * sp.Pm * Az * sp.Pp) := by
      have hsub : sp.Pp * (Az * A0 * Az) * sp.Pp = sp.Pp * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pp :=
        congrArg (fun M => sp.Pp * (Az * M * Az) * sp.Pp) sp.hA0_eq
      calc sp.Pp * (Az * A0 * Az) * sp.Pp = sp.Pp * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pp := hsub
        _ = (sp.Pp * Az * sp.Pp) * Az * sp.Pp - sp.Pp * Az * sp.Pm * Az * sp.Pp := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = -(sp.Pp * Az * sp.Pm * Az * sp.Pp) := by rw [hpp]; simp
    have erhs : sp.Pp * ((∑ s, z s * z s) • A0) * sp.Pp = (∑ s, z s * z s) • sp.Pp := by
      rw [Matrix.mul_smul, Matrix.smul_mul, sp.hPpA0, sp.hPp_sq]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, emid, e3, erhs] at h2
    have hmat : sp.Pp * Az * sp.Pm * Az * sp.Pp + (2 : ℝ) • (sp.Pp * Az * sp.P0 * Az * sp.Pp) = (∑ s, z s * z s) • sp.Pp := by
      ext i j; have hij := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linarith
    have hev : ∑ i, xp i * (sp.Pp * Az * sp.Pm * Az * sp.Pp + (2 : ℝ) • (sp.Pp * Az * sp.P0 * Az * sp.Pp)).mulVec xp i =
        ∑ i, xp i * ((∑ s, z s * z s) • sp.Pp).mulVec xp i := by rw [hmat]
    have hL : ∑ i, xp i * (sp.Pp * Az * sp.Pm * Az * sp.Pp + (2 : ℝ) • (sp.Pp * Az * sp.P0 * Az * sp.Pp)).mulVec xp i =
        (∑ i, xp i * (sp.Pp * Az * sp.Pm * Az * sp.Pp).mulVec xp i) +
        2 * (∑ i, xp i * (sp.Pp * Az * sp.P0 * Az * sp.Pp).mulVec xp i) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i, xp i * ((∑ s, z s * z s) • sp.Pp).mulVec xp i = (∑ s, z s * z s) * ∑ i, xp i * xp i := by
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hxp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR, hquad_PQP sp.Pp sp.Pm sp.hPpT sp.hPmT sp.hPm_sq xp hxp,
      hquad_PQP sp.Pp sp.P0 sp.hPpT sp.hP0T sp.hP0_sq xp hxp] at hev
    exact hev
  · intro x0 hx0
    have h2 := congrArg (fun M => sp.P0 * M * sp.P0) hpol.2
    have e1 : sp.P0 * (A0 * (Az * Az)) * sp.P0 = 0 := by
      calc sp.P0 * (A0 * (Az * Az)) * sp.P0 = (sp.P0 * A0) * (Az * Az) * sp.P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hP0A0]; simp
    have e3 : sp.P0 * ((Az * Az) * A0) * sp.P0 = 0 := by
      calc sp.P0 * ((Az * Az) * A0) * sp.P0 = sp.P0 * (Az * Az) * (A0 * sp.P0) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hA0P0]; simp
    have erhs : sp.P0 * ((∑ s, z s * z s) • A0) * sp.P0 = 0 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, sp.hP0A0]; simp
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e3, erhs, zero_add, add_zero] at h2
    have hsub : sp.P0 * Az * sp.Pp * Az * sp.P0 - sp.P0 * Az * sp.Pm * Az * sp.P0 = 0 := by
      have h3 : sp.P0 * (Az * (sp.Pp - sp.Pm) * Az) * sp.P0 = 0 := by rw [← sp.hA0_eq]; exact h2
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h3
    have hmat : sp.P0 * Az * sp.Pp * Az * sp.P0 = sp.P0 * Az * sp.Pm * Az * sp.P0 := sub_eq_zero.1 hsub
    rw [← hquad_PQP sp.P0 sp.Pp sp.hP0T sp.hPpT sp.hPp_sq x0 hx0,
      ← hquad_PQP sp.P0 sp.Pm sp.hP0T sp.hPmT sp.hPm_sq x0 hx0, hmat]

private lemma exists_kernel_of_rank1_B
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (hATr : ∀ s, (A s).trace = 0)
    (hAy2Tr : ∀ y : Fin 10 → ℝ, (Ay_of A y * Ay_of A y).trace = 12 * ∑ s, y s * y s)
    (y z1 : Fin 10 → ℝ)
    (hy : ∑ s, y s * y s = 1) (hz1 : ∑ s, z1 s * z1 s = 1) (hyz1 : ∑ s, y s * z1 s = 0)
    (hsq : Ay_of A z1 * Ay_of A z1 = Ay_of A y * Ay_of A y)
    (hB0 : ∀ z : Fin 10 → ℝ, (∑ s, y s * z s = 0) → (∑ s, z1 s * z s = 0) →
      (Ay_of A y * Ay_of A y + Ay_of A y) * Ay_of A z * (Ay_of A y * Ay_of A y - Ay_of A y) = 0) :
    ∃ e : Fin 21 → ℝ, (∑ i, e i * e i = 1) ∧ ∀ s, (A s).mulVec e = 0 := by
  set A0 := Ay_of A y
  have hAyT : ∀ w : Fin 10 → ℝ, (Ay_of A w).transpose = Ay_of A w := fun w => by
    simp only [Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hA03 : A0 * A0 * A0 = A0 := by have h := hAy3 y; rw [hy, one_smul] at h; exact h
  have hA0Tr : A0.trace = 0 := by
    simp only [A0, Ay_of, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [Matrix.trace_smul, hATr s, smul_zero]
  have hA02Tr : (A0 * A0).trace = 12 := by have h := hAy2Tr y; rw [hy, mul_one] at h; exact h
  let sp := mkSpecProj21 (hAyT y) hA03 hA0Tr hA02Tr
  obtain ⟨R, hRorth, hR0, hR1⟩ := exists_orth10_sending_e0_e1 hy hz1 hyz1
  have hR' : R * R.transpose = 1 := mul_eq_one_comm.1 hRorth
  let tail : Fin 8 → Fin 10 := fun t => ⟨2 + t.val, by omega⟩
  let zvec : (Fin 8 → ℝ) → (Fin 10 → ℝ) := fun z s => ∑ t : Fin 8, z t * R s (tail t)
  have hzvec_y : ∀ z : Fin 8 → ℝ, ∑ s, y s * zvec z s = 0 := by
    intro z; simp only [zvec, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h0 : ∑ s, y s * R s (tail t) = 0 := by
      have h := congrFun (congrFun hRorth 0) (tail t)
      have hne : (0 : Fin 10) ≠ tail t := by intro heq; have := congrArg Fin.val heq; dsimp [tail] at this; omega
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne, ite_false] at h
      rw [← h]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
    have h1 : ∑ s, y s * (z t * R s (tail t)) = z t * ∑ s, y s * R s (tail t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1, h0, mul_zero]
  have hzvec_z1 : ∀ z : Fin 8 → ℝ, ∑ s, z1 s * zvec z s = 0 := by
    intro z; simp only [zvec, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h0 : ∑ s, z1 s * R s (tail t) = 0 := by
      have h := congrFun (congrFun hRorth 1) (tail t)
      have hne : (1 : Fin 10) ≠ tail t := by intro heq; have := congrArg Fin.val heq; dsimp [tail] at this; omega
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne, ite_false] at h
      rw [← h]; exact Finset.sum_congr rfl fun s _ => by rw [hR1 s]
    have h1 : ∑ s, z1 s * (z t * R s (tail t)) = z t * ∑ s, z1 s * R s (tail t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1, h0, mul_zero]
  have hzvec_norm : ∀ z : Fin 8 → ℝ, ∑ s, zvec z s * zvec z s = ∑ t : Fin 8, z t * z t := by
    intro z
    simp only [zvec, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.sum_comm]
    have hcol : ∀ t2 : Fin 8, ∑ s, z t1 * R s (tail t1) * (z t2 * R s (tail t2)) =
        (if t2 = t1 then 1 else 0) * (z t1 * z t1) := fun t2 => by
      have h := congrFun (congrFun hRorth (tail t1)) (tail t2)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      have hinj : (tail t1 = tail t2) ↔ (t2 = t1) := by
        constructor
        · intro heq; ext; have := congrArg Fin.val heq; dsimp [tail] at this; omega
        · intro heq; rw [heq]
      have h' : ∑ s, R s (tail t1) * R s (tail t2) = if t2 = t1 then 1 else 0 := by
        by_cases ht : t2 = t1
        · subst ht; simpa using h
        · have hne : tail t1 ≠ tail t2 := fun heq => ht (hinj.1 heq)
          simpa [ht, hne] using h
      have hpull : ∑ s, z t1 * R s (tail t1) * (z t2 * R s (tail t2)) =
          (z t1 * z t2) * ∑ s, R s (tail t1) * R s (tail t2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [hpull, h']; by_cases ht : t2 = t1
      · subst ht; simp
      · simp [ht]
    calc ∑ t2 : Fin 8, ∑ s, z t1 * R s (tail t1) * (z t2 * R s (tail t2))
        = ∑ t2 : Fin 8, (if t2 = t1 then 1 else 0) * (z t1 * z t1) := Finset.sum_congr rfl fun t2 _ => hcol t2
      _ = z t1 * z t1 := by rw [Finset.sum_eq_single t1 (fun t2 _ ht => by simp [ht]) (by simp)]; simp
  have hPmAzPp : ∀ z : Fin 8 → ℝ, sp.Pm * Ay_of A (zvec z) * sp.Pp = 0 := by
    intro z
    have h := hB0 (zvec z) (hzvec_y z) (hzvec_z1 z)
    have hPp_2 : A0 * A0 + A0 = (2 : ℝ) • sp.Pp := by
      ext i j; have e1 := congrFun (congrFun sp.hA0_eq i) j; have e2 := congrFun (congrFun sp.hA02_eq i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢; linarith
    have hPm_2 : A0 * A0 - A0 = (2 : ℝ) • sp.Pm := by
      ext i j; have e1 := congrFun (congrFun sp.hA0_eq i) j; have e2 := congrFun (congrFun sp.hA02_eq i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢; linarith
    rw [hPp_2, hPm_2] at h
    have hPpPm : sp.Pp * Ay_of A (zvec z) * sp.Pm = 0 := by
      ext i j; have hij := congrFun (congrFun h i) j
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢; linarith
    have ht := congrArg Matrix.transpose hPpPm
    simpa only [Matrix.transpose_mul, sp.hPpT, sp.hPmT, hAyT, Matrix.transpose_zero, Matrix.mul_assoc] using ht
  let μ : (Fin 8 → ℝ) → (Fin 21 → ℝ) → (Fin 21 → ℝ) := fun z u =>
    Real.sqrt 2 • sp.P0.mulVec ((Ay_of A (zvec z)).mulVec u)
  have hμ_P0 : ∀ z u, sp.P0.mulVec (μ z u) = μ z u := fun z u => by
    dsimp only [μ]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, sp.hP0_sq]
  have hμ_lin_z : ∀ z u, μ z u = ∑ t : Fin 8, z t • μ (Pi.single t 1) u := by
    intro z u
    have hAz : Ay_of A (zvec z) = ∑ t : Fin 8, z t • Ay_of A (zvec (Pi.single t 1)) := by
      ext i j
      simp only [Ay_of, zvec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hP0_sum : ∀ f : Fin 8 → Fin 21 → ℝ, sp.P0.mulVec (∑ t, f t) = ∑ t, sp.P0.mulVec (f t) := fun f => by
      ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    dsimp only [μ]
    rw [hAz, Matrix.sum_mulVec, hP0_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_comm]
  have hμ_norm : ∀ z : Fin 8 → ℝ, ∀ u : Fin 21 → ℝ, sp.Pp.mulVec u = u →
      ∑ i, μ z u i * μ z u i = (∑ t : Fin 8, z t * z t) * ∑ i, u i * u i := by
    intro z u hu
    have hPm0 : sp.Pm.mulVec ((Ay_of A (zvec z)).mulVec u) = 0 := by
      have h1 : sp.Pm.mulVec ((Ay_of A (zvec z)).mulVec u) = (sp.Pm * Ay_of A (zvec z) * sp.Pp).mulVec u := by
        simp only [← Matrix.mulVec_mulVec, hu]
      rw [h1, hPmAzPp z, Matrix.zero_mulVec]
    have hpb := (polar_blocks21 A hAT hAy3 y hy sp (zvec z) (hzvec_y z)).2.1 u hu
    rw [hPm0, hzvec_norm z] at hpb
    simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add] at hpb
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hL : ∑ i, μ z u i * μ z u i = 2 * ∑ i, sp.P0.mulVec ((Ay_of A (zvec z)).mulVec u) i ^ 2 := by
      simp only [μ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc Real.sqrt 2 * sp.P0.mulVec ((Ay_of A (zvec z)).mulVec u) i *
            (Real.sqrt 2 * sp.P0.mulVec ((Ay_of A (zvec z)).mulVec u) i)
          = (Real.sqrt 2 * Real.sqrt 2) * sp.P0.mulVec ((Ay_of A (zvec z)).mulVec u) i ^ 2 := by ring
        _ = 2 * sp.P0.mulVec ((Ay_of A (zvec z)).mulVec u) i ^ 2 := by rw [hsq2]
    rw [hL, hpb]
  have hμ_pol_z : ∀ (z1' z2' : Fin 8 → ℝ) (u : Fin 21 → ℝ), sp.Pp.mulVec u = u →
      ∑ i, μ z1' u i * μ z2' u i = (∑ t : Fin 8, z1' t * z2' t) * ∑ i, u i * u i := by
    intro z1' z2' u hu
    have hadd : ∀ i, μ (z1' + z2') u i = μ z1' u i + μ z2' u i := fun i => by
      rw [hμ_lin_z (z1' + z2') u, hμ_lin_z z1' u, hμ_lin_z z2' u]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h1 := hμ_norm (z1' + z2') u hu
    have h2 := hμ_norm z1' u hu
    have h3 := hμ_norm z2' u hu
    simp_rw [hadd] at h1
    have hL : ∑ i, (μ z1' u i + μ z2' u i) * (μ z1' u i + μ z2' u i) =
        (∑ i, μ z1' u i * μ z1' u i) + 2 * (∑ i, μ z1' u i * μ z2' u i) + ∑ i, μ z2' u i * μ z2' u i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ t, (z1' + z2') t * (z1' + z2') t =
        (∑ t, z1' t * z1' t) + 2 * (∑ t, z1' t * z2' t) + ∑ t, z2' t * z2' t := by
      simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hL, hR] at h1; linarith
  have hμ_pol_u : ∀ (z : Fin 8 → ℝ) (u1' u2' : Fin 21 → ℝ), sp.Pp.mulVec u1' = u1' → sp.Pp.mulVec u2' = u2' →
      ∑ i, μ z u1' i * μ z u2' i = (∑ t : Fin 8, z t * z t) * ∑ i, u1' i * u2' i := by
    intro z u1' u2' hu1' hu2'
    have hadd : ∀ i, μ z (u1' + u2') i = μ z u1' i + μ z u2' i := fun i => by
      simp only [μ, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
    have h1 := hμ_norm z (u1' + u2') (by rw [Matrix.mulVec_add, hu1', hu2'])
    have h2 := hμ_norm z u1' hu1'
    have h3 := hμ_norm z u2' hu2'
    simp_rw [hadd] at h1
    have hL : ∑ i, (μ z u1' i + μ z u2' i) * (μ z u1' i + μ z u2' i) =
        (∑ i, μ z u1' i * μ z u1' i) + 2 * (∑ i, μ z u1' i * μ z u2' i) + ∑ i, μ z u2' i * μ z u2' i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i, (u1' + u2') i * (u1' + u2') i =
        (∑ i, u1' i * u1' i) + 2 * (∑ i, u1' i * u2' i) + ∑ i, u2' i * u2' i := by
      simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR] at h1; linarith
  obtain ⟨u1, hu1_norm, hu1_Pp⟩ := exists_unit_of_symm_idemp_trace_pos sp.hPp_sq (by rw [sp.hPpTr]; norm_num)
  let b : Fin 8 → (Fin 21 → ℝ) := fun t => μ (Pi.single t 1) u1
  have hb_P0 : ∀ t, sp.P0.mulVec (b t) = b t := fun t => hμ_P0 _ _
  have hb_orth : ∀ s t : Fin 8, ∑ i, b s i * b t i = if s = t then 1 else 0 := fun s t => by
    have h := hμ_pol_z (Pi.single s 1) (Pi.single t 1) u1 hu1_Pp
    rw [hu1_norm, mul_one] at h
    have hsing : ∑ r : Fin 8, (Pi.single s (1 : ℝ) : Fin 8 → ℝ) r * (Pi.single t (1 : ℝ) : Fin 8 → ℝ) r =
        if s = t then 1 else 0 := by
      rw [Finset.sum_eq_single s (fun r _ hr => by simp [Pi.single_eq_of_ne hr]) (by simp)]
      by_cases hst : s = t <;> simp [hst, Pi.single_apply]
    rw [h, hsing]
  let Bproj : Matrix (Fin 21) (Fin 21) ℝ := ∑ t : Fin 8, Matrix.vecMulVec (b t) (b t)
  have hBprojT : Bproj.transpose = Bproj := by
    simp only [Bproj, Matrix.transpose_sum, Matrix.transpose_vecMulVec]
  have hBproj_P0 : Bproj * sp.P0 = Bproj := by
    simp only [Bproj, Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have : ∑ k, b t i * b t k * sp.P0 k j = b t i * ∑ k, sp.P0 j k * b t k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have hk : sp.P0 k j = sp.P0 j k := congrFun (congrFun sp.hP0T j) k; rw [hk]; ring
    rw [this]; change b t i * sp.P0.mulVec (b t) j = _; rw [hb_P0 t]
  have hP0_Bproj : sp.P0 * Bproj = Bproj := by
    have h := congrArg Matrix.transpose hBproj_P0
    simpa only [Matrix.transpose_mul, sp.hP0T, hBprojT] using h
  have hBproj_sq : Bproj * Bproj = Bproj := by
    dsimp only [Bproj]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    have hper : ∀ t : Fin 8, Matrix.vecMulVec (b s) (b s) * Matrix.vecMulVec (b t) (b t) =
        (if s = t then (1 : ℝ) else 0) • Matrix.vecMulVec (b s) (b t) := fun t => by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      have : ∑ k, b s i * b s k * (b t k * b t j) = (∑ k, b s k * b t k) * (b s i * b t j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hb_orth s t]
    simp_rw [hper]
    rw [Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [ite_true, one_smul]
  have hBproj_tr : Bproj.trace = 8 := by
    simp only [Bproj, Matrix.trace_sum]
    have hper : ∀ t : Fin 8, (Matrix.vecMulVec (b t) (b t)).trace = 1 := fun t => by
      simpa only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, ite_true] using hb_orth t t
    simp_rw [hper]; norm_num
  let Pe : Matrix (Fin 21) (Fin 21) ℝ := sp.P0 - Bproj
  have hPeT : Pe.transpose = Pe := by simp [Pe, Matrix.transpose_sub, sp.hP0T, hBprojT]
  have hPe_sq : Pe * Pe = Pe := by
    simp only [Pe, Matrix.sub_mul, Matrix.mul_sub, sp.hP0_sq, hBproj_P0, hP0_Bproj, hBproj_sq]
    abel
  have hPe_tr : Pe.trace = 1 := by
    simp only [Pe, Matrix.trace_sub, sp.hP0Tr, hBproj_tr]; norm_num
  obtain ⟨e, he_norm, he_Pe⟩ := exists_unit_of_symm_idemp_trace_pos hPe_sq (by rw [hPe_tr]; norm_num)
  have he_P0 : sp.P0.mulVec e = e := by
    have h1 : sp.P0 * Pe = Pe := by simp only [Pe, Matrix.mul_sub, sp.hP0_sq, hP0_Bproj]
    rw [← he_Pe, Matrix.mulVec_mulVec, h1]
  have hBmv : ∀ (w : Fin 21 → ℝ) (i : Fin 21), Bproj.mulVec w i = ∑ s : Fin 8, (∑ j, b s j * w j) * b s i := by
    intro w i
    simp only [Bproj, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  have he_b0 : ∀ t : Fin 8, ∑ i, b t i * e i = 0 := by
    intro t
    have h1 : Bproj * Pe = 0 := by simp only [Pe, Matrix.mul_sub, hBproj_P0, hBproj_sq, sub_self]
    have h2 : Bproj.mulVec e = 0 := by rw [← he_Pe, Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec]
    have h3 : ∑ i, e i * Bproj.mulVec e i = 0 := by rw [h2]; simp
    have h4 : ∑ i, e i * Bproj.mulVec e i = ∑ s : Fin 8, (∑ i, b s i * e i) ^ 2 := by
      simp_rw [hBmv, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [sq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h4] at h3
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 h3 t (Finset.mem_univ t))
  have hPe_eq : Pe = Matrix.vecMulVec e e := by
    set Q := Pe - Matrix.vecMulVec e e
    have hQT : Q.transpose = Q := by simp [Q, Matrix.transpose_sub, hPeT, Matrix.transpose_vecMulVec]
    have hPe_ee : Pe * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      have : ∑ k, Pe i k * (e k * e j) = (Pe.mulVec e i) * e j := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, he_Pe]
    have hee_Pe : Matrix.vecMulVec e e * Pe = Matrix.vecMulVec e e := by
      have h := congrArg Matrix.transpose hPe_ee
      simpa only [Matrix.transpose_mul, Matrix.transpose_vecMulVec, hPeT] using h
    have hee_sq : Matrix.vecMulVec e e * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      have : ∑ k, e i * e k * (e k * e j) = (∑ k, e k * e k) * (e i * e j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, he_norm, one_mul]
    have hQsq : Q * Q = Q := by
      simp only [Q, Matrix.sub_mul, Matrix.mul_sub, hPe_sq, hPe_ee, hee_Pe, hee_sq]; abel
    have hQtr : Q.trace = 0 := by
      have hee_tr : (Matrix.vecMulVec e e).trace = 1 := by
        simpa only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply] using he_norm
      simp only [Q, Matrix.trace_sub, hPe_tr, hee_tr, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_symm_idemp_trace_zero hQT hQsq hQtr)
  have hP0_decomp : ∀ w : Fin 21 → ℝ, sp.P0.mulVec w = w →
      w = (∑ t : Fin 8, (∑ i, b t i * w i) • b t) + (∑ i, e i * w i) • e := by
    intro w hw
    have hP0_sum : sp.P0 = Bproj + Matrix.vecMulVec e e := by
      rw [← hPe_eq]; simp [Pe]
    have h1 : w = Bproj.mulVec w + (Matrix.vecMulVec e e).mulVec w := by
      rw [← Matrix.add_mulVec, ← hP0_sum, hw]
    conv_lhs => rw [h1]
    congr 1
    · ext i; rw [hBmv w i]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  -- Now prove <e, μ z u2> = 0 for every unit u2 in V+ orthogonal to u1!
  have hμ_orth_e : ∀ u2 : Fin 21 → ℝ, sp.Pp.mulVec u2 = u2 →
      (∑ i, u1 i * u2 i = 0) → (∑ i, u2 i * u2 i = 1) →
      ∀ t : Fin 8, ∑ i, e i * μ (Pi.single t 1) u2 i = 0 := by
    intro u2 hu2_Pp hu12 hu2_norm
    let M : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun s t => ∑ i, b s i * μ (Pi.single t 1) u2 i
    let a : Fin 8 → ℝ := fun t => ∑ i, e i * μ (Pi.single t 1) u2 i
    have hdecomp : ∀ z : Fin 8 → ℝ,
        μ z u2 = (∑ s : Fin 8, M.mulVec z s • b s) + (∑ t : Fin 8, a t * z t) • e := by
      intro z
      have h := hP0_decomp (μ z u2) (hμ_P0 z u2)
      rw [h]; congr 1
      · refine Finset.sum_congr rfl fun s _ => congrArg (· • b s) ?_
        rw [hμ_lin_z z u2]
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
      · congr 1
        rw [hμ_lin_z z u2]
        simp only [a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
    have hMT : M.transpose = -M := by
      have hquad : ∀ z : Fin 8 → ℝ, ∑ s, ∑ t, (M + M.transpose) s t * z s * z t =
          ∑ s, ∑ t, (0 : Matrix (Fin 8) (Fin 8) ℝ) s t * z s * z t := by
        intro z
        have hdot0 : ∑ i, μ z u1 i * μ z u2 i = 0 := by
          rw [hμ_pol_u z u1 u2 hu1_Pp hu2_Pp, hu12, mul_zero]
        have hdot_eq : ∑ i, μ z u1 i * μ z u2 i = ∑ s, z s * M.mulVec z s := by
          rw [hμ_lin_z z u1, hdecomp z]
          have hbe : ∑ i, (∑ s : Fin 8, z s • b s) i * ((∑ t : Fin 8, a t * z t) • e) i = 0 := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            conv_lhs => arg 2; ext i; rw [Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ => ?_
            have : ∑ i, z s * b s i * ((∑ t, a t * z t) * e i) =
                z s * (∑ t, a t * z t) * ∑ i, b s i * e i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [this, he_b0 s, mul_zero]
          have hbb : ∑ i, (∑ s : Fin 8, z s • b s) i * (∑ r : Fin 8, M.mulVec z r • b r) i =
              ∑ s, z s * M.mulVec z s := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
            have hper : ∀ r : Fin 8, ∑ i, z s * b s i * (M.mulVec z r * b r i) =
                (if s = r then 1 else 0) * (z s * M.mulVec z r) := fun r => by
              have : ∑ i, z s * b s i * (M.mulVec z r * b r i) =
                  (∑ i, b s i * b r i) * (z s * M.mulVec z r) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
              rw [this, hb_orth s r]
            simp_rw [hper]
            rw [Finset.sum_eq_single s (fun r _ hr => by simp [Ne.symm hr]) (by simp)]; simp
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          change (∑ i, (∑ s : Fin 8, z s • b s) i * (∑ r : Fin 8, M.mulVec z r • b r) i) +
            (∑ i, (∑ s : Fin 8, z s • b s) i * ((∑ t : Fin 8, a t * z t) • e) i) = _
          rw [hbb, hbe, add_zero]
        have hzMz : ∑ s, ∑ t, M s t * z s * z t = 0 := by
          rw [hdot_eq] at hdot0
          have : ∑ s, ∑ t, M s t * z s * z t = ∑ s, z s * M.mulVec z s := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
          rw [this, hdot0]
        have hsw : ∑ s, ∑ t, M t s * z s * z t = ∑ s, ∑ t, M s t * z s * z t := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
        have hex : ∑ s, ∑ t, (M s t + M t s) * z s * z t =
            (∑ s, ∑ t, M s t * z s * z t) + ∑ s, ∑ t, M t s * z s * z t := by
          simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
        rw [hex, hsw, hzMz, add_zero]
      have h0 := symm_mat_eq_of_quad (by simp [Matrix.transpose_add, add_comm]) (by simp) hquad
      ext s t; have h := congrFun (congrFun h0 s) t
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply, Matrix.neg_apply] at h ⊢; linarith
    have hMM : M.transpose * M + Matrix.vecMulVec a a = 1 := by
      refine symm_mat_eq_of_quad (by simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_vecMulVec])
        (by simp) fun z => ?_
      have hn := hμ_norm z u2 hu2_Pp
      rw [hu2_norm, mul_one, hdecomp z] at hn
      have hnorm_rhs : ∑ i, ((∑ s : Fin 8, M.mulVec z s • b s) + (∑ t : Fin 8, a t * z t) • e) i *
          ((∑ s : Fin 8, M.mulVec z s • b s) + (∑ t : Fin 8, a t * z t) • e) i =
          (∑ s : Fin 8, M.mulVec z s * M.mulVec z s) + (∑ t : Fin 8, a t * z t) * (∑ t : Fin 8, a t * z t) := by
        have hcross : ∑ i, (∑ s : Fin 8, M.mulVec z s • b s) i * ((∑ t : Fin 8, a t * z t) • e) i = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          conv_lhs => arg 2; ext i; rw [Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ => ?_
          have : ∑ i, M.mulVec z s * b s i * ((∑ t, a t * z t) * e i) =
              M.mulVec z s * (∑ t, a t * z t) * ∑ i, b s i * e i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, he_b0 s, mul_zero]
        have hbb : ∑ i, (∑ s : Fin 8, M.mulVec z s • b s) i * (∑ r : Fin 8, M.mulVec z r • b r) i =
            ∑ s : Fin 8, M.mulVec z s * M.mulVec z s := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          have hper : ∀ r : Fin 8, ∑ i, M.mulVec z s * b s i * (M.mulVec z r * b r i) =
              (if s = r then 1 else 0) * (M.mulVec z s * M.mulVec z r) := fun r => by
            have : ∑ i, M.mulVec z s * b s i * (M.mulVec z r * b r i) =
                (∑ i, b s i * b r i) * (M.mulVec z s * M.mulVec z r) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [this, hb_orth s r]
          simp_rw [hper]
          rw [Finset.sum_eq_single s (fun r _ hr => by simp [Ne.symm hr]) (by simp)]; simp
        have hee : ∑ i, ((∑ t : Fin 8, a t * z t) • e) i * ((∑ t : Fin 8, a t * z t) • e) i =
            (∑ t : Fin 8, a t * z t) * (∑ t : Fin 8, a t * z t) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          have : ∑ i, (∑ t, a t * z t) * e i * ((∑ t, a t * z t) * e i) =
              ((∑ t, a t * z t) * (∑ t, a t * z t)) * ∑ i, e i * e i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, he_norm, mul_one]
        have hex : ∑ i, ((∑ s : Fin 8, M.mulVec z s • b s) i + ((∑ t : Fin 8, a t * z t) • e) i) *
            ((∑ s : Fin 8, M.mulVec z s • b s) i + ((∑ t : Fin 8, a t * z t) • e) i) =
            (∑ i, (∑ s : Fin 8, M.mulVec z s • b s) i * (∑ s : Fin 8, M.mulVec z s • b s) i) +
            2 * (∑ i, (∑ s : Fin 8, M.mulVec z s • b s) i * ((∑ t : Fin 8, a t * z t) • e) i) +
            ∑ i, ((∑ t : Fin 8, a t * z t) • e) i * ((∑ t : Fin 8, a t * z t) • e) i := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        simp only [Pi.add_apply] at hex ⊢
        rw [hex, hbb, hcross, hee]; ring
      rw [hnorm_rhs] at hn
      have hL : ∑ s, ∑ t, (M.transpose * M + Matrix.vecMulVec a a) s t * z s * z t =
          (∑ r : Fin 8, M.mulVec z r * M.mulVec z r) + (∑ t : Fin 8, a t * z t) * (∑ t : Fin 8, a t * z t) := by
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
        · simp only [Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      have hR : ∑ s, ∑ t, (1 : Matrix (Fin 8) (Fin 8) ℝ) s t * z s * z t = ∑ s : Fin 8, z s * z s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single s (fun t _ ht => by simp [Matrix.one_apply, Ne.symm ht]) (by simp)]
        simp [Matrix.one_apply]
      rw [hL, hR, hn]
    have ha0 : a = 0 := skew_rank1_pert_zero hMT hMM
    intro t; exact congrFun ha0 t
  -- Extend to all u in V+:
  have hμ_all_e : ∀ u : Fin 21 → ℝ, sp.Pp.mulVec u = u → ∀ t : Fin 8, ∑ i, e i * μ (Pi.single t 1) u i = 0 := by
    intro u hu t
    set c := ∑ i, u1 i * u i
    set up : Fin 21 → ℝ := u - c • u1
    have hup_Pp : sp.Pp.mulVec up = up := by
      simp only [up, Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hu1_Pp]
    have hup_orth : ∑ i, u1 i * up i = 0 := by
      simp only [up, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have : ∑ i, u1 i * (c * u1 i) = c * ∑ i, u1 i * u1 i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hu1_norm, mul_one]; dsimp [c]; ring
    have hup_e : ∑ i, e i * μ (Pi.single t 1) up i = 0 := by
      by_cases hup0 : up = 0
      · simp [μ, hup0]
      · have hpos := vec_pos_of_ne_zero hup0
        set r := Real.sqrt (∑ i, up i * up i)
        have hr2 : r ^ 2 = ∑ i, up i * up i := Real.sq_sqrt hpos.le
        have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
        set u2 : Fin 21 → ℝ := r⁻¹ • up
        have hu2_Pp : sp.Pp.mulVec u2 = u2 := by simp [u2, Matrix.mulVec_smul, hup_Pp]
        have hu2_orth : ∑ i, u1 i * u2 i = 0 := by
          have : ∑ i, u1 i * (r⁻¹ * up i) = r⁻¹ * ∑ i, u1 i * up i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          simp only [u2, Pi.smul_apply, smul_eq_mul, this, hup_orth, mul_zero]
        have hu2_norm : ∑ i, u2 i * u2 i = 1 := by
          have : ∑ i, (r⁻¹ * up i) * (r⁻¹ * up i) = (r ^ 2)⁻¹ * ∑ i, up i * up i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          simp only [u2, Pi.smul_apply, smul_eq_mul, this, hr2, inv_mul_cancel₀ hpos.ne']
        have h0 := hμ_orth_e u2 hu2_Pp hu2_orth hu2_norm t
        have hsc : ∑ i, e i * μ (Pi.single t 1) u2 i = r⁻¹ * ∑ i, e i * μ (Pi.single t 1) up i := by
          simp only [μ, u2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsc] at h0
        exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hr0)
    have hdec : u = c • u1 + up := by ext i; simp [up]
    rw [hdec]
    have hadd : ∀ i, μ (Pi.single t 1) (c • u1 + up) i = c * b t i + μ (Pi.single t 1) up i := fun i => by
      simp only [μ, b, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hadd, mul_add, Finset.sum_add_distrib, hup_e, add_zero]
    have : ∑ i, e i * (c * b t i) = c * ∑ i, b t i * e i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, he_b0 t, mul_zero]
  -- Now prove (Ay_of A (col r R)).mulVec e = 0 for all r : Fin 10!
  have hAt_e0 : (Ay_of A (fun s => R s 0)).mulVec e = 0 := by
    have h1 : Ay_of A (fun s => R s 0) = A0 := by
      simp only [A0, Ay_of]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
    rw [h1, ← he_P0, Matrix.mulVec_mulVec, sp.hA0P0, Matrix.zero_mulVec]
  have hAt_e1 : (Ay_of A (fun s => R s 1)).mulVec e = 0 := by
    have h1 : Ay_of A (fun s => R s 1) = Ay_of A z1 := by
      simp only [Ay_of]; exact Finset.sum_congr rfl fun s _ => by rw [hR1 s]
    have hA0e : A0.mulVec e = 0 := by rw [← he_P0, Matrix.mulVec_mulVec, sp.hA0P0, Matrix.zero_mulVec]
    have hA02e : (A0 * A0).mulVec e = 0 := by rw [← Matrix.mulVec_mulVec, hA0e, Matrix.mulVec_zero]
    rw [h1]
    refine eq_zero_of_sum_sq_zero ?_
    rw [dot_mulVec_symm (hAyT z1) e ((Ay_of A z1).mulVec e), Matrix.mulVec_mulVec, hsq, hA02e]
    simp
  have hAt_et : ∀ t : Fin 8, (Ay_of A (fun s => R s (tail t))).mulVec e = 0 := by
    intro t
    have hcol : (fun s => R s (tail t)) = zvec (Pi.single t 1) := by
      funext s; simp only [zvec, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [hcol]
    set Az := Ay_of A (zvec (Pi.single t 1))
    have hPp0 : sp.Pp.mulVec (Az.mulVec e) = 0 := by
      ext i
      set ei : Fin 21 → ℝ := Pi.single i 1
      have h0 := hμ_all_e (sp.Pp.mulVec ei) (by rw [Matrix.mulVec_mulVec, sp.hPp_sq]) t
      have hsq2_pos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have h1 : ∑ j, e j * μ (Pi.single t 1) (sp.Pp.mulVec ei) j =
          Real.sqrt 2 * ∑ j, sp.Pp.mulVec (Az.mulVec e) j * ei j := by
        have hpull : ∑ j, e j * μ (Pi.single t 1) (sp.Pp.mulVec ei) j =
            Real.sqrt 2 * ∑ j, e j * sp.P0.mulVec (Az.mulVec (sp.Pp.mulVec ei)) j := by
          simp only [μ, Az, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull]
        congr 1
        rw [← dot_mulVec_symm sp.hP0T e, he_P0, ← dot_mulVec_symm (hAyT _) e, ← dot_mulVec_symm sp.hPpT]
      rw [h1] at h0
      have h2 := (mul_eq_zero.1 h0).resolve_left hsq2_pos
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [ei, Pi.single_eq_of_ne hj]) (by simp)] at h2
      simpa [ei] using h2
    have hPm0 : sp.Pm.mulVec (Az.mulVec e) = 0 := by
      have hpb := (polar_blocks21 A hAT hAy3 y hy sp (zvec (Pi.single t 1)) (hzvec_y _)).2.2 e he_P0
      rw [hPp0] at hpb
      simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero] at hpb
      refine eq_zero_of_sum_sq_zero ?_
      simpa only [sq] using hpb.symm
    have hP00 : sp.P0.mulVec (Az.mulVec e) = 0 := by
      have hpb := (polar_blocks21 A hAT hAy3 y hy sp (zvec (Pi.single t 1)) (hzvec_y _)).1.2.2
      have h1 : sp.P0.mulVec (Az.mulVec e) = (sp.P0 * Az * sp.P0).mulVec e := by
        simp only [← Matrix.mulVec_mulVec, he_P0]
      rw [h1, hpb, Matrix.zero_mulVec]
    have hsum : Az.mulVec e = sp.Pp.mulVec (Az.mulVec e) + sp.Pm.mulVec (Az.mulVec e) + sp.P0.mulVec (Az.mulVec e) := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    rw [hsum, hPp0, hPm0, hP00, add_zero, add_zero]
  have hAt_all : ∀ r : Fin 10, (Ay_of A (fun s => R s r)).mulVec e = 0 := by
    intro r
    by_cases hr0 : r = 0
    · rw [hr0]; exact hAt_e0
    · by_cases hr1 : r = 1
      · rw [hr1]; exact hAt_e1
      · have hge : 2 ≤ r.val := by
          have h0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
          have h1 : r.val ≠ 1 := fun h => hr1 (Fin.ext h)
          omega
        have hr_eq : r = tail ⟨r.val - 2, by omega⟩ := by ext; dsimp [tail]; omega
        rw [hr_eq]; exact hAt_et ⟨r.val - 2, by omega⟩
  refine ⟨e, he_norm, fun s => ?_⟩
  ext i
  have h1 : ∑ r : Fin 10, R s r * (Ay_of A (fun u => R u r)).mulVec e i = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [hAt_all r, Pi.zero_apply, mul_zero]
  have h2 : ∑ r : Fin 10, R s r * (Ay_of A (fun u => R u r)).mulVec e i = (A s).mulVec e i := by
    simp only [Ay_of, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hper : ∀ u : Fin 10, ∑ r : Fin 10, R s r * (R u r * (A u).mulVec e i) =
        (if s = u then 1 else 0) * (A u).mulVec e i := fun u => by
      have h := congrFun (congrFun hR' s) u
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      rw [← h, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hper]
    rw [Finset.sum_eq_single s (fun u _ hu => by simp [Ne.symm hu]) (by simp)]; simp
  rw [← h2, h1]; rfl

end Helpers

theorem main : H1 → H2 →
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  dsimp only [OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1]
  intro A Q v hAT hQ1 hQ2 hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv
  obtain ⟨y, z1, hy, hz1, hyz1, hanti, hsq⟩ :=
    h1 A Q v hAT hQ1 hQ2 hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv
  have hB0 :=
    h2 A Q v y z1 hAT hQ1 hQ2 hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv hy hz1 hyz1 hanti hsq
  exact exists_kernel_of_rank1_B A hAT hAy3 hATr hAy2Tr y z1 hy hz1 hyz1 hsq hB0

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

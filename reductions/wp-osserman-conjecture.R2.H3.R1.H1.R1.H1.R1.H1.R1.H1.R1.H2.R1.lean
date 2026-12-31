import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Sub-reduction of the negative branch (21, 10) ideal-to-Clifford criterion:
-- * H1: 32-dim to 21-dim Ozeki-Takeuchi extraction for (21, 10) plus A_s v_{a,t} + A_t v_{a,s} = 0.
-- * H2: Ideal-to-J-structure on R^21 (no 32-dim tensor): produces unit common kernel vector e and
--   complex structure J on R^10 with q_a(x) = <e, x> sum_s J_{a,s} p_s(x).
-- * Proved here: from H2 + OT equations, A_y A_{Jy} + A_{Jy} A_y = 0, A_y^2 = A_{Jy}^2, OT-42 on
--   e^perp, h0_c6 on e^perp, and P_-(y) A_z P_+(y) = 0 for z perp y, J y; and final Clifford
--   block assembly w a s = J a s * e + wp a s from H3.
-- * H3: Syzygy-block reconstruction on e^perp from (A, e, J) (no 32-dim tensor, no Q).
--
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators

/-- Ozeki-Takeuchi extraction on R^21 for type (21, 10) plus A_s v_{a,t} + A_t v_{a,s} = 0. -/
def H1 : Prop :=
 ∀ (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
  (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ) (v : Fin 10 → Fin 10 → Fin 21 → ℝ),
 let p s x := ∑ i, ∑ j, A s i j * x i * x j
 let q a x := ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k
 let g y x i := ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)
 let M (y : Fin 10 → ℝ) := ∑ s, y s • A s
 let ny (y : Fin 10 → ℝ) := ∑ s, y s * y s
 let nx (x : Fin 21 → ℝ) := ∑ i, x i * x i
 let mv (B : Matrix (Fin 21) (Fin 21) ℝ) x := B.mulVec x
 let ix (i : Fin 21) : Fin 32 := ⟨1 + i.1, by omega⟩
 let iy (s : Fin 10) : Fin 32 := ⟨22 + s.1, by omega⟩
 (∀ a b c d, T a b c d = T b a c d ∧ T a b c d = T a c b d ∧ T a b c d = T a b d c) →
 (∀ (z : Fin 32 → ℝ), ∑ a, (∑ b, ∑ c, ∑ d, T a b c d * z b * z c * z d) ^ 2 = (∑ a, z a * z a) ^ 3) →
 (∀ (z : Fin 32 → ℝ), ∑ a, ∑ c, ∑ d, T a a c d * z c * z d = (-2) * ∑ a, z a * z a) → T 0 0 0 0 = 1 →
 (∀ i j : Fin 31, 6 * T 0 0 i.succ j.succ = if i = j then (if i.1 < 21 then 2 else -6) else 0) →
 (∀ s i j, A s i j = 3 / 2 * T 0 (iy s) (ix i) (ix j)) →
 (∀ s i j k, Q s i j k = 1 / 2 * T (iy s) (ix i) (ix j) (ix k)) →
 (∀ a x, q a x = ∑ s, (∑ i, v a s i * x i) * p s x) →
 (∀ y, M y * M y * M y = ny y • M y) ∧ (∀ s, (A s).trace = 0) ∧ (∀ y, (M y * M y).trace = 12 * ny y) ∧
 (∀ y x, ∑ i, mv (M y) x i * g y x i = 0) ∧
 (∀ y x, ∑ i, mv (M y * M y) x i * g y x i = 2 * ny y * ∑ a, y a * q a x) ∧
 (∀ y x, (∑ s, y s * p s x) ^ 2 + ∑ i, g y x i ^ 2 + 3 * ny y * ∑ s, p s x ^ 2 -
  4 * ∑ s, p s x * ∑ i, mv (A s) x i * mv (M y * M y) x i - 4 * nx x * ∑ i, mv (M y) x i ^ 2 +
  4 * ∑ s, (∑ i, mv (A s) x i * mv (M y) x i) ^ 2 = 0) ∧
 (∀ x, ∑ s, p s x * q s x = 0) ∧
 (∀ x, ∑ s, q s x ^ 2 + ∑ i, (∑ s, p s x * mv (A s) x i) ^ 2 = nx x * ∑ s, p s x ^ 2) ∧
 (∀ a s t, mv (A s) (v a t) + mv (A t) (v a s) = 0)

/-- Ideal-to-J-structure on R^21 for type (21, 10): produces unit common kernel vector e and
complex structure J on R^10 with q_a(x) = <e, x> sum_s J a s p_s(x). -/
def H2 : Prop :=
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
    ∃ (e : Fin 21 → ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ),
      (∑ i, e i * e i = 1) ∧ (∀ s, (A s).mulVec e = 0) ∧
      J.transpose = -J ∧ J * J = -1 ∧
      ∀ a x, q a x = (∑ i, e i * x i) * ∑ s, J a s * p s x

/-- Syzygy-block reconstruction on e^perp for type (21, 10) from (A, e, J). -/
def H3 : Prop :=
  ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (e : Fin 21 → ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ),
    let p := fun s x => ∑ i, ∑ j, A s i j * x i * x j
    let M := fun y : Fin 10 → ℝ => ∑ s, y s • A s
    let Ax := fun s x i => ∑ j, A s i j * x j
    let ny := fun y : Fin 10 → ℝ => ∑ s, y s * y s
    let nx := fun x : Fin 21 → ℝ => ∑ i, x i * x i
    (∀ s, (A s).transpose = A s) → (∀ y, M y * M y * M y = ny y • M y) →
    (∀ s, (A s).trace = 0) → (∀ y, (M y * M y).trace = 12 * ny y) →
    (∑ i, e i * e i = 1) → (∀ s, (A s).mulVec e = 0) → J.transpose = -J → J * J = -1 →
    (∀ y, M y * M (J.mulVec y) + M (J.mulVec y) * M y = 0) →
    (∀ y, M y * M y = M (J.mulVec y) * M (J.mulVec y)) →
    (∀ y x, ∑ i, e i * x i = 0 →
      (∑ s, y s * p s x) ^ 2 + (∑ s, J.mulVec y s * p s x) ^ 2 + 3 * ny y * (∑ s, p s x ^ 2) -
      4 * (∑ s, p s x * ∑ i, Ax s x i * (M y * M y).mulVec x i) - 4 * nx x * (∑ i, (M y).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, Ax s x i * (M y).mulVec x i) ^ 2) = 0) →
    (∀ x, ∑ i, e i * x i = 0 → (∑ i, (∑ s, p s x * Ax s x i) ^ 2) = nx x * ∑ s, p s x ^ 2) →
    (∀ y z, ny y = 1 → ∑ s, y s * z s = 0 → ∑ s, J.mulVec y s * z s = 0 →
      (M y * M y - M y) * M z * (M y * M y + M y) = 0) →
    ∃ wp : Fin 10 → Fin 10 → (Fin 21 → ℝ),
      (∀ a s, wp a s = -wp s a) ∧ (∀ a s, ∑ i, wp a s i * e i = 0) ∧
      (∀ y i, ∑ a, ∑ s, y a * J.mulVec y s * wp a s i = 0) ∧
      (∀ a x, ∑ s, (∑ i, wp a s i * x i) * p s x = 0) ∧
      (∀ y x, ∑ i, e i * x i = 0 →
        (∑ i, (∑ s, y s * Ax s x i) ^ 2) + (∑ s, (∑ a, y a * ∑ i, wp a s i * x i) ^ 2) = ny y * nx x)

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

private lemma finrank_range_idemp {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P * P = P) {k : ℕ} (htr : P.trace = (k : ℝ)) :
    Module.finrank ℝ (LinearMap.range P.toLin') = k := by
  have hid : IsIdempotentElem P.toLin' := by
    show P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hP]
  have h1 : (Module.finrank ℝ (LinearMap.range P.toLin') : ℝ) = (k : ℝ) := by
    rw [← (LinearMap.IsIdempotentElem.isProj_range _ hid).trace, Matrix.trace_toLin'_eq, htr]
  exact_mod_cast h1


private def pform (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (s : Fin 10) (x : Fin 21 → ℝ) : ℝ :=
  ∑ i, ∑ j, A s i j * x i * x j

private def qform (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ) (a : Fin 10) (x : Fin 21 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k

private def gqform (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ) (a : Fin 10) (x : Fin 21 → ℝ) (i : Fin 21) : ℝ :=
  3 * ∑ j, ∑ k, Q a i j k * x j * x k

private def Ay_of (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (y : Fin 10 → ℝ) : Matrix (Fin 21) (Fin 21) ℝ :=
  ∑ s, y s • A s


private lemma dot_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M)
    (u v : Fin n → ℝ) :
    ∑ i, (M.mulVec u i) * v i = ∑ i, u i * (M.mulVec v i) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : M j i = M i j := congrFun (congrFun hM i) j; rw [hji]; ring

private lemma dot_idemp_sq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPT : P.transpose = P) (hPsq : P * P = P) (u : Fin n → ℝ) :
    ∑ i, P.mulVec u i * P.mulVec u i = ∑ i, u i * P.mulVec u i := by
  rw [dot_mulVec_symm hPT u (P.mulVec u), Matrix.mulVec_mulVec, hPsq]

private lemma orth10_sum_cols {R : Matrix (Fin 10) (Fin 10) ℝ} (hR : R.transpose * R = 1)
    (f g : Fin 10 → ℝ) :
    ∑ t : Fin 10, (∑ s, R s t * f s) * (∑ s, R s t * g s) = ∑ s, f s * g s := by
  have hR' : R * R.transpose = 1 := mul_eq_one_comm.1 hR
  have hrow : ∀ a b : Fin 10, ∑ t, R a t * R b t = if a = b then 1 else 0 := fun a b => by
    have h := congrFun (congrFun hR' a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have h1 : ∑ t : Fin 10, (∑ s, R s t * f s) * (∑ u, R u t * g u) =
      ∑ s, ∑ u, (∑ t, R s t * R u t) * f s * g u := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [h1]; refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [hrow]; rw [Finset.sum_eq_single s (fun u _ hu => by simp [Ne.symm hu]) (by simp)]; simp


-- Spectral projections of A0 with A0^T = A0, A0^3 = A0, tr A0 = 0, tr (A0^2) = 12
private structure SpecProj (A0 : Matrix (Fin 21) (Fin 21) ℝ) where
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
  hA0Pp : A0 * Pp = Pp
  hPpA0 : Pp * A0 = Pp
  hA0Pm : A0 * Pm = -Pm
  hPmA0 : Pm * A0 = -Pm
  hA0P0 : A0 * P0 = 0
  hP0A0 : P0 * A0 = 0
  hA0_eq : A0 = Pp - Pm
  hA02_eq : A0 * A0 = Pp + Pm
  hdimPp : Module.finrank ℝ (LinearMap.range Pp.toLin') = 6
  hdimP0 : Module.finrank ℝ (LinearMap.range P0.toLin') = 9

private noncomputable def mkSpecProj {A0 : Matrix (Fin 21) (Fin 21) ℝ}
    (hA0T : A0.transpose = A0) (hA03 : A0 * A0 * A0 = A0)
    (hA0Tr : A0.trace = 0) (hA02Tr : (A0 * A0).trace = 12) : SpecProj A0 := by
  set Pp : Matrix (Fin 21) (Fin 21) ℝ := (1 / 2 : ℝ) • (A0 * A0 + A0)
  set Pm : Matrix (Fin 21) (Fin 21) ℝ := (1 / 2 : ℝ) • (A0 * A0 - A0)
  set P0 : Matrix (Fin 21) (Fin 21) ℝ := 1 - A0 * A0
  have hA03' : A0 * (A0 * A0) = A0 := by rw [← Matrix.mul_assoc, hA03]
  have hA04 : A0 * A0 * (A0 * A0) = A0 * A0 := by
    calc A0 * A0 * (A0 * A0) = (A0 * A0 * A0) * A0 := by simp only [Matrix.mul_assoc]
      _ = A0 * A0 := by rw [hA03]
  have hPpT : Pp.transpose = Pp := by simp [Pp, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, hA0T]
  have hPmT : Pm.transpose = Pm := by simp [Pm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hA0T]
  have hP0T : P0.transpose = P0 := by simp [P0, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hA0T]
  have hPp_sq : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hA04, hA03', hA03, smul_smul]
    ext i j; simp; ring
  have hPm_sq : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hA04, hA03', hA03, smul_smul]
    ext i j; simp; ring
  have hP0_sq : P0 * P0 = P0 := by
    simp only [P0, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA04]
    ext i j; simp
  have hPpm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, hA04, hA03', hA03]
    ext i j; simp; ring
  have hPmp : Pm * Pp = 0 := by
    have := congrArg Matrix.transpose hPpm; simpa [Matrix.transpose_mul, hPpT, hPmT] using this
  have hPp0 : Pp * P0 = 0 := by
    simp only [Pp, P0, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, hA04, hA03', hA03]
    ext i j; simp
  have hP0p : P0 * Pp = 0 := by
    have := congrArg Matrix.transpose hPp0; simpa [Matrix.transpose_mul, hPpT, hP0T] using this
  have hPm0 : Pm * P0 = 0 := by
    simp only [Pm, P0, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hA04, hA03', hA03]
    ext i j; simp
  have hP0m : P0 * Pm = 0 := by
    have := congrArg Matrix.transpose hPm0; simpa [Matrix.transpose_mul, hPmT, hP0T] using this
  have hA0Pp : A0 * Pp = Pp := by
    simp only [Pp, Matrix.mul_smul, Matrix.mul_add, hA03']; ext i j; simp [Pp]; ring
  have hPpA0 : Pp * A0 = Pp := by
    have := congrArg Matrix.transpose hA0Pp; simpa [Matrix.transpose_mul, hPpT, hA0T] using this
  have hA0Pm : A0 * Pm = -Pm := by
    simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, hA03']; ext i j; simp [Pm]; ring
  have hPmA0 : Pm * A0 = -Pm := by
    have := congrArg Matrix.transpose hA0Pm; simpa [Matrix.transpose_mul, hPmT, hA0T] using this
  have hA0P0 : A0 * P0 = 0 := by
    simp only [P0, Matrix.mul_sub, Matrix.mul_one, hA03', sub_self]
  have hP0A0 : P0 * A0 = 0 := by
    have := congrArg Matrix.transpose hA0P0; simpa [Matrix.transpose_mul, hP0T, hA0T] using this
  exact
    { Pp := Pp, Pm := Pm, P0 := P0
      hPpT := hPpT, hPmT := hPmT, hP0T := hP0T
      hPp_sq := hPp_sq, hPm_sq := hPm_sq, hP0_sq := hP0_sq
      hPpm := hPpm, hPmp := hPmp, hPp0 := hPp0, hP0p := hP0p, hPm0 := hPm0, hP0m := hP0m
      hPsum := by ext i j; simp [Pp, Pm, P0]; ring
      hA0Pp := hA0Pp, hPpA0 := hPpA0, hA0Pm := hA0Pm, hPmA0 := hPmA0, hA0P0 := hA0P0, hP0A0 := hP0A0
      hA0_eq := by ext i j; simp [Pp, Pm]; ring
      hA02_eq := by ext i j; simp [Pp, Pm]; ring
      hdimPp := finrank_range_idemp hPp_sq (by
        simp only [Pp, Matrix.trace_smul, Matrix.trace_add, hA02Tr, hA0Tr, smul_eq_mul]; norm_num)
      hdimP0 := finrank_range_idemp hP0_sq (by
        simp only [P0, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hA02Tr]; norm_num) }

private lemma polar_blocks
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (y : Fin 10 → ℝ) (hy : ∑ s, y s * y s = 1)
    (sp : SpecProj (Ay_of A y))
    (z : Fin 10 → ℝ) (hzy : ∑ s, y s * z s = 0) :
    let Az := Ay_of A z
    (sp.Pp * Az * sp.Pp = 0 ∧ sp.Pm * Az * sp.Pm = 0 ∧ sp.P0 * Az * sp.P0 = 0) ∧
    (∀ xp : Fin 21 → ℝ, sp.Pp.mulVec xp = xp →
      (∑ i, sp.Pm.mulVec (Az.mulVec xp) i ^ 2) +
      2 * (∑ i, sp.P0.mulVec (Az.mulVec xp) i ^ 2) = (∑ s, z s * z s) * ∑ i, xp i * xp i) ∧
    (∀ xm : Fin 21 → ℝ, sp.Pm.mulVec xm = xm →
      (∑ i, sp.Pp.mulVec (Az.mulVec xm) i ^ 2) +
      2 * (∑ i, sp.P0.mulVec (Az.mulVec xm) i ^ 2) = (∑ s, z s * z s) * ∑ i, xm i * xm i) := by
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
  -- Diagonal blocks vanish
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
  -- Helper to compute <u, P * Az * Q * Az * P u> = |Q (Az u)|^2 when P u = u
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
  · -- Norm identity on Pp
    intro xp hxp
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
  · -- Norm identity on Pm
    intro xm hxm
    have h2 := congrArg (fun M => sp.Pm * M * sp.Pm) hpol.2
    have e1 : sp.Pm * (A0 * (Az * Az)) * sp.Pm = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by
      calc sp.Pm * (A0 * (Az * Az)) * sp.Pm
          = (sp.Pm * A0) * Az * 1 * Az * sp.Pm := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = -(sp.Pm * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pm) := by rw [sp.hPmA0, ← sp.hPsum]; simp
        _ = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + (sp.Pm * Az * sp.Pm) * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by rw [hmm]; simp
    have e3 : sp.Pm * ((Az * Az) * A0) * sp.Pm = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by
      calc sp.Pm * ((Az * Az) * A0) * sp.Pm
          = sp.Pm * Az * 1 * Az * (A0 * sp.Pm) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = -(sp.Pm * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pm) := by rw [sp.hA0Pm, ← sp.hPsum]; simp
        _ = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + (sp.Pm * Az * sp.Pm) * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by rw [hmm]; simp
    have emid : sp.Pm * (Az * A0 * Az) * sp.Pm = sp.Pm * Az * sp.Pp * Az * sp.Pm := by
      have hsub : sp.Pm * (Az * A0 * Az) * sp.Pm = sp.Pm * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pm :=
        congrArg (fun M => sp.Pm * (Az * M * Az) * sp.Pm) sp.hA0_eq
      calc sp.Pm * (Az * A0 * Az) * sp.Pm = sp.Pm * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pm := hsub
        _ = sp.Pm * Az * sp.Pp * Az * sp.Pm - (sp.Pm * Az * sp.Pm) * Az * sp.Pm := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pp * Az * sp.Pm := by rw [hmm]; simp
    have erhs : sp.Pm * ((∑ s, z s * z s) • A0) * sp.Pm = -((∑ s, z s * z s) • sp.Pm) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, sp.hPmA0, Matrix.neg_mul, sp.hPm_sq, smul_neg]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, emid, e3, erhs] at h2
    have hmat : sp.Pm * Az * sp.Pp * Az * sp.Pm + (2 : ℝ) • (sp.Pm * Az * sp.P0 * Az * sp.Pm) = (∑ s, z s * z s) • sp.Pm := by
      ext i j; have hij := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linarith
    have hev : ∑ i, xm i * (sp.Pm * Az * sp.Pp * Az * sp.Pm + (2 : ℝ) • (sp.Pm * Az * sp.P0 * Az * sp.Pm)).mulVec xm i =
        ∑ i, xm i * ((∑ s, z s * z s) • sp.Pm).mulVec xm i := by rw [hmat]
    have hL : ∑ i, xm i * (sp.Pm * Az * sp.Pp * Az * sp.Pm + (2 : ℝ) • (sp.Pm * Az * sp.P0 * Az * sp.Pm)).mulVec xm i =
        (∑ i, xm i * (sp.Pm * Az * sp.Pp * Az * sp.Pm).mulVec xm i) +
        2 * (∑ i, xm i * (sp.Pm * Az * sp.P0 * Az * sp.Pm).mulVec xm i) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i, xm i * ((∑ s, z s * z s) • sp.Pm).mulVec xm i = (∑ s, z s * z s) * ∑ i, xm i * xm i := by
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hxm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR, hquad_PQP sp.Pm sp.Pp sp.hPmT sp.hPpT sp.hPp_sq xm hxm,
      hquad_PQP sp.Pm sp.P0 sp.hPmT sp.hP0T sp.hP0_sq xm hxm] at hev
    exact hev

private lemma pform_add_symm {M : Matrix (Fin 21) (Fin 21) ℝ} (hMT : M.transpose = M)
    (u w : Fin 21 → ℝ) :
    (∑ i, ∑ j, M i j * (u + w) i * (u + w) j) =
      (∑ i, ∑ j, M i j * u i * u j) + 2 * (∑ i, (M.mulVec u i) * w i) + (∑ i, ∑ j, M i j * w i * w j) := by
  have hsw : ∑ i, ∑ j, M i j * w i * u j = ∑ i, ∑ j, M i j * u i * w j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : M j i = M i j := congrFun (congrFun hMT i) j; rw [hji]; ring
  have hmv : ∑ i, (M.mulVec u i) * w i = ∑ i, ∑ j, M i j * u i * w j := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : M j i = M i j := congrFun (congrFun hMT i) j; rw [hji]
  have hex : ∑ i, ∑ j, M i j * (u + w) i * (u + w) j =
      (∑ i, ∑ j, M i j * u i * u j) + (∑ i, ∑ j, M i j * u i * w j) +
      (∑ i, ∑ j, M i j * w i * u j) + (∑ i, ∑ j, M i j * w i * w j) := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hex, hsw, hmv]; ring

private lemma pform_diag_zero {P M : Matrix (Fin 21) (Fin 21) ℝ}
    (hPT : P.transpose = P) (hPM : P * M * P = 0)
    (u : Fin 21 → ℝ) (hu : P.mulVec u = u) :
    ∑ i, ∑ j, M i j * u i * u j = 0 := by
  have h1 : ∑ i, ∑ j, M i j * u i * u j = ∑ i, u i * (P * M * P).mulVec u i := by
    have hmv : (P * M * P).mulVec u = P.mulVec (M.mulVec u) := by
      simp only [← Matrix.mulVec_mulVec, hu]
    rw [hmv, ← dot_mulVec_symm hPT, hu]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hPM, Matrix.zero_mulVec]; simp


-- Deduce H2 hypotheses from H1 conclusion + OT equations
private lemma from_H1_to_H2_hyps
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (e : Fin 21 → ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hQ1 : ∀ a i j k, Q a i j k = Q a j i k)
    (hQ2 : ∀ a i j k, Q a i j k = Q a i k j)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (hATr : ∀ s : Fin 10, (A s).trace = 0)
    (hAy2Tr : ∀ y : Fin 10 → ℝ, (Ay_of A y * Ay_of A y).trace = 12 * ∑ s, y s * y s)
    (hOT2 : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ),
      ∑ i, (∑ j, Ay_of A y i j * x j) * (∑ a, y a * gqform Q a x i) = 0)
    (hOT42 : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ),
      (∑ s, y s * pform A s x) ^ 2 +
      (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
      3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
      4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay_of A y * Ay_of A y) i j * x j)) -
      4 * (∑ i, x i * x i) * (∑ i, (∑ j, Ay_of A y i j * x j) ^ 2) +
      4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay_of A y i j * x j)) ^ 2) = 0)
    (h06 : ∀ x : Fin 21 → ℝ,
      (∑ s : Fin 10, qform Q s x ^ 2) +
      (∑ i : Fin 21, (∑ s : Fin 10, pform A s x * ∑ j, A s i j * x j) ^ 2) =
      (∑ i, x i * x i) * ∑ s : Fin 10, pform A s x ^ 2)
    (he1 : ∑ i, e i * e i = 1)
    (hAe : ∀ s, (A s).mulVec e = 0)
    (hJT : J.transpose = -J) (hJ2 : J * J = -1)
    (hqJ : ∀ (a : Fin 10) (x : Fin 21 → ℝ),
      qform Q a x = (∑ i, e i * x i) * ∑ s, J a s * pform A s x) :
    (∀ y : Fin 10 → ℝ,
      Ay_of A y * Ay_of A (J.mulVec y) + Ay_of A (J.mulVec y) * Ay_of A y = 0) ∧
    (∀ y : Fin 10 → ℝ,
      Ay_of A y * Ay_of A y = Ay_of A (J.mulVec y) * Ay_of A (J.mulVec y)) ∧
    (∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ), ∑ i, e i * x i = 0 →
      (∑ s, y s * pform A s x) ^ 2 +
      (∑ s, J.mulVec y s * pform A s x) ^ 2 +
      3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
      4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay_of A y * Ay_of A y) i j * x j)) -
      4 * (∑ i, x i * x i) * (∑ i, (∑ j, Ay_of A y i j * x j) ^ 2) +
      4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay_of A y i j * x j)) ^ 2) = 0) ∧
    (∀ x : Fin 21 → ℝ, ∑ i, e i * x i = 0 →
      (∑ i : Fin 21, (∑ s : Fin 10, pform A s x * ∑ j, A s i j * x j) ^ 2) =
      (∑ i, x i * x i) * ∑ s : Fin 10, pform A s x ^ 2) ∧
    (∀ y z : Fin 10 → ℝ, ∑ s, y s * y s = 1 → ∑ s, y s * z s = 0 → ∑ s, J.mulVec y s * z s = 0 →
      (Ay_of A y * Ay_of A y - Ay_of A y) * Ay_of A z * (Ay_of A y * Ay_of A y + Ay_of A y) = 0) := by
  have hJsk : ∀ a s, J a s = -J s a := fun a s => by
    have h := congrFun (congrFun hJT s) a; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact h
  have hAyT : ∀ y, (Ay_of A y).transpose = Ay_of A y := fun y => by
    simp only [Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hAye : ∀ y, (Ay_of A y).mulVec e = 0 := fun y => by
    simp only [Ay_of, Matrix.sum_mulVec, Matrix.smul_mulVec]
    exact Finset.sum_eq_zero fun s _ => by rw [hAe s, smul_zero]
  have hqy_J : ∀ y x, ∑ a, y a * qform Q a x = -(∑ i, e i * x i) * ∑ s, J.mulVec y s * pform A s x := by
    intro y x; simp_rw [hqJ]
    have h1 : ∑ a, y a * ((∑ i, e i * x i) * ∑ s, J a s * pform A s x) =
        (∑ i, e i * x i) * ∑ s, (∑ a, y a * J a s) * pform A s x := by
      have hL : ∑ a, y a * ((∑ i, e i * x i) * ∑ s, J a s * pform A s x) =
          ∑ a, ∑ s, y a * ((∑ i, e i * x i) * (J a s * pform A s x)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      have hR : (∑ i, e i * x i) * ∑ s, (∑ a, y a * J a s) * pform A s x =
          ∑ s, ∑ a, (∑ i, e i * x i) * (y a * J a s * pform A s x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        have h1 : (∑ a, y a * J a s) * pform A s x = ∑ a, y a * J a s * pform A s x := Finset.sum_mul _ _ _
        rw [h1, Finset.mul_sum]
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
    rw [h1]; have h2 : ∀ s, ∑ a, y a * J a s = -J.mulVec y s := fun s => by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [hJsk a s]; ring
    simp_rw [h2]; simp [Finset.sum_neg_distrib]
  -- Compute gradient of q_y(x) = -<e, x> * p_{Jy}(x)
  have hgqy_J : ∀ y x i, ∑ a, y a * gqform Q a x i =
      -(∑ s, J.mulVec y s * pform A s x) * e i - 2 * (∑ k, e k * x k) * (Ay_of A (J.mulVec y)).mulVec x i := by
    intro y x i
    set Qy : Fin 21 → Fin 21 → Fin 21 → ℝ := fun a b c => ∑ s, y s * Q s a b c
    set ei : Fin 21 → ℝ := Pi.single i 1
    set AJy := Ay_of A (J.mulVec y)
    have hQy_eq : ∀ w, ∑ a, y a * qform Q a w = ∑ a, ∑ b, ∑ c, Qy a b c * w a * w b * w c := fun w => by
      simp only [qform, Qy, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hpoly : ∀ r : ℝ,
        ((∑ a, y a * qform Q a x) + (∑ k, e k * x k) * (∑ s, J.mulVec y s * pform A s x)) +
        ((∑ a, y a * gqform Q a x i) + (∑ s, J.mulVec y s * pform A s x) * e i +
          2 * (∑ k, e k * x k) * AJy.mulVec x i) * r +
        (3 * (∑ a, ∑ b, ∑ c, Qy a b c * ei a * ei b * x c) +
          (∑ k, e k * x k) * AJy i i + 2 * e i * AJy.mulVec x i) * r ^ 2 +
        ((∑ a, y a * qform Q a ei) + e i * AJy i i) * r ^ 3 = 0 := by
      intro r
      have hL : ∑ a, y a * qform Q a (x + r • ei) =
          (∑ a, y a * qform Q a x) + r * (∑ a, y a * gqform Q a x i) +
          3 * r ^ 2 * (∑ a, ∑ b, ∑ c, Qy a b c * ei a * ei b * x c) + r ^ 3 * ∑ a, y a * qform Q a ei := by
        rw [hQy_eq, symm3_add_smul (S := Qy)
          (fun a b c => Finset.sum_congr rfl fun s _ => by rw [hQ1])
          (fun a b c => Finset.sum_congr rfl fun s _ => by rw [hQ2]),
          ← hQy_eq, ← hQy_eq]
        have hg : 3 * ∑ a, ∑ b, ∑ c, Qy a b c * ei a * x b * x c = ∑ a, y a * gqform Q a x i := by
          rw [Finset.sum_eq_single i (fun a _ ha => by simp [ei, Pi.single_eq_of_ne ha]) (by simp)]
          simp only [ei, Pi.single_eq_same, Qy, gqform, Finset.mul_sum, Finset.sum_mul]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => by ring
        rw [← hg]; ring
      have hR : ∑ a, y a * qform Q a (x + r • ei) =
          -((∑ k, e k * x k) + r * e i) * ((∑ s, J.mulVec y s * pform A s x) + 2 * r * AJy.mulVec x i + r ^ 2 * AJy i i) := by
        rw [hqy_J]
        have he_r : ∑ k, e k * (x + r • ei) k = (∑ k, e k * x k) + r * e i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_eq_single i (fun k _ hk => by simp [ei, Pi.single_eq_of_ne hk]) (by simp)]; simp [ei]; ring
        have hp_r : ∑ s, J.mulVec y s * pform A s (x + r • ei) =
            (∑ s, J.mulVec y s * pform A s x) + 2 * r * AJy.mulVec x i + r ^ 2 * AJy i i := by
          have h1 : ∀ w, ∑ s, J.mulVec y s * pform A s w = ∑ a, ∑ b, AJy a b * w a * w b := fun w => by
            simp only [pform, AJy, Ay_of, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
          rw [h1, h1, pform_add_symm (hAyT (J.mulVec y))]
          have hmv : ∑ a, AJy.mulVec x a * (r • ei) a = r * AJy.mulVec x i := by
            rw [Finset.sum_eq_single i (fun a _ ha => by simp [ei, Pi.single_eq_of_ne ha]) (by simp)]; simp [ei]; ring
          have hsq : ∑ a, ∑ b, AJy a b * (r • ei) a * (r • ei) b = r ^ 2 * AJy i i := by
            rw [Finset.sum_eq_single i (fun a _ ha => by simp [ei, Pi.single_eq_of_ne ha]) (by simp)]
            rw [Finset.sum_eq_single i (fun b _ hb => by simp [ei, Pi.single_eq_of_ne hb]) (by simp)]; simp [ei]; ring
          rw [hmv, hsq]; ring
        rw [he_r, hp_r]
      linarith
    linarith [(poly3_zero hpoly).2.1]
  -- 1) Anticommutation: Ay * AJy + AJy * Ay = 0 from OT-2
  have hanti : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A (J.mulVec y) + Ay_of A (J.mulVec y) * Ay_of A y = 0 := by
    intro y
    set Ay := Ay_of A y; set AJy := Ay_of A (J.mulVec y)
    refine symm_mat_eq_of_quad
      (by rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hAyT, hAyT, add_comm])
      Matrix.transpose_zero fun x => ?_
    have hstep : ∀ x' : Fin 21 → ℝ, (∑ k, e k * x' k) * (∑ i, Ay.mulVec x' i * AJy.mulVec x' i) = 0 := by
      intro x'; have h := hOT2 y x'; simp_rw [hgqy_J] at h
      have hde : ∑ i, Ay.mulVec x' i * e i = 0 := by rw [dot_mulVec_symm (hAyT y), hAye]; simp
      have hex : ∑ i, (∑ j, Ay i j * x' j) * (-(∑ s, J.mulVec y s * pform A s x') * e i -
            2 * (∑ k, e k * x' k) * AJy.mulVec x' i) =
          -(∑ s, J.mulVec y s * pform A s x') * (∑ i, Ay.mulVec x' i * e i) -
          2 * (∑ k, e k * x' k) * (∑ i, Ay.mulVec x' i * AJy.mulVec x' i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by change Ay.mulVec x' i * _ = _; ring
      rw [hex, hde] at h; linarith
    have heval : ∀ t : ℝ, (∑ k, e k * (x + t • e) k) * (∑ i, Ay.mulVec x i * AJy.mulVec x i) = 0 := by
      intro t; have h := hstep (x + t • e)
      have ha1 : Ay.mulVec (x + t • e) = Ay.mulVec x := by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAye, smul_zero, add_zero]
      have ha2 : AJy.mulVec (x + t • e) = AJy.mulVec x := by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAye, smul_zero, add_zero]
      rw [ha1, ha2] at h; exact h
    have hex1 : ∑ k, e k * (x + (1 - ∑ j, e j * x j) • e) k = 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have : ∑ k, e k * ((1 - ∑ j, e j * x j) * e k) = (1 - ∑ j, e j * x j) * ∑ k, e k * e k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, he1]; ring
    have hdot0 : ∑ i, Ay.mulVec x i * AJy.mulVec x i = 0 := by
      have h := heval (1 - ∑ j, e j * x j); rw [hex1, one_mul] at h; exact h
    have hquad : ∑ i, ∑ j, (Ay * AJy + AJy * Ay) i j * x i * x j = 2 * ∑ i, Ay.mulVec x i * AJy.mulVec x i := by
      have h1' : ∑ i, ∑ j, (Ay * AJy) i j * x i * x j = ∑ i, Ay.mulVec x i * AJy.mulVec x i := by
        have : ∑ i, Ay.mulVec x i * AJy.mulVec x i = ∑ i, x i * (Ay * AJy).mulVec x i := by
          rw [dot_mulVec_symm (hAyT y), Matrix.mulVec_mulVec]
        rw [this]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2' : ∑ i, ∑ j, (AJy * Ay) i j * x i * x j = ∑ i, Ay.mulVec x i * AJy.mulVec x i := by
        have : ∑ i, Ay.mulVec x i * AJy.mulVec x i = ∑ i, x i * (AJy * Ay).mulVec x i := by
          rw [show ∑ i, Ay.mulVec x i * AJy.mulVec x i = ∑ i, AJy.mulVec x i * Ay.mulVec x i from
            Finset.sum_congr rfl fun i _ => mul_comm _ _, dot_mulVec_symm (hAyT (J.mulVec y)), Matrix.mulVec_mulVec]
        rw [this]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, h1', h2']; ring
    rw [hquad, hdot0]; simp
  -- 2) Same square + OT-42-perp from OT-42 at x + t • e
  have hOT42_split : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ), ∑ i, e i * x i = 0 →
      (∑ i, (Ay_of A (J.mulVec y)).mulVec x i ^ 2 = ∑ i, (Ay_of A y).mulVec x i ^ 2) ∧
      ((∑ s, y s * pform A s x) ^ 2 +
       (∑ s, J.mulVec y s * pform A s x) ^ 2 +
       3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
       4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay_of A y * Ay_of A y) i j * x j)) -
       4 * (∑ i, x i * x i) * (∑ i, (∑ j, Ay_of A y i j * x j) ^ 2) +
       4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay_of A y i j * x j)) ^ 2) = 0) := by
    intro y x hxe
    set Ay := Ay_of A y; set AJy := Ay_of A (J.mulVec y)
    have hpoly : ∀ t : ℝ,
        ((∑ s, y s * pform A s x) ^ 2 + (∑ s, J.mulVec y s * pform A s x) ^ 2 +
         3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
         4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay * Ay) i j * x j)) -
         4 * (∑ i, x i * x i) * (∑ i, (∑ j, Ay i j * x j) ^ 2) +
         4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) ^ 2)) +
        0 * t +
        (4 * (∑ i, AJy.mulVec x i ^ 2) - 4 * (∑ i, Ay.mulVec x i ^ 2)) * t ^ 2 = 0 := by
      intro t
      have h := hOT42 y (x + t • e)
      have hAx_t : ∀ s i, ∑ j, A s i j * (x + t • e) j = ∑ j, A s i j * x j := fun s i => by
        change (A s).mulVec (x + t • e) i = (A s).mulVec x i
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAe s, smul_zero, add_zero]
      have hp_t : ∀ s, pform A s (x + t • e) = pform A s x := fun s => by
        change ∑ i, ∑ j, A s i j * (x + t • e) i * (x + t • e) j = _
        rw [pform_add_symm (hAT s)]
        have h1 : ∑ i, (A s).mulVec x i * (t • e) i = 0 := by
          rw [dot_mulVec_symm (hAT s), Matrix.mulVec_smul, hAe s]; simp
        have h2 : ∑ i, ∑ j, A s i j * (t • e) i * (t • e) j = 0 := by
          have : ∑ i, ∑ j, A s i j * (t • e) i * (t • e) j = ∑ i, (t • e) i * (A s).mulVec (t • e) i := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [this, Matrix.mulVec_smul, hAe s]; simp
        rw [h1, h2]; simp [pform]
      have hAy_t : ∀ i, ∑ j, Ay i j * (x + t • e) j = Ay.mulVec x i := fun i => by
        change Ay.mulVec (x + t • e) i = _; rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAye, smul_zero, add_zero]
      have hAy2_t : ∀ i, ∑ j, (Ay * Ay) i j * (x + t • e) j = ∑ j, (Ay * Ay) i j * x j := fun i => by
        change (Ay * Ay).mulVec (x + t • e) i = (Ay * Ay).mulVec x i
        have hAy2e : (Ay * Ay).mulVec e = 0 := by rw [← Matrix.mulVec_mulVec, hAye, Matrix.mulVec_zero]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAy2e, smul_zero, add_zero]
      have hAJy_t : ∀ i, AJy.mulVec (x + t • e) i = AJy.mulVec x i := fun i => by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAye, smul_zero, add_zero]
      have he_t : ∑ k, e k * (x + t • e) k = t := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hxe, zero_add]
        have : ∑ k, e k * (t * e k) = t * ∑ k, e k * e k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, he1, mul_one]
      have hnx_t : ∑ i, (x + t • e) i * (x + t • e) i = (∑ i, x i * x i) + t ^ 2 := by
        have hex : ∑ i, (x i + t * e i) * (x i + t * e i) =
            (∑ i, x i * x i) + 2 * t * (∑ i, e i * x i) + t ^ 2 * ∑ i, e i * e i := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, hxe, he1] using by ring
      have hgq_sq : ∑ i, (∑ a, y a * gqform Q a (x + t • e) i) ^ 2 =
          (∑ s, J.mulVec y s * pform A s x) ^ 2 + 4 * t ^ 2 * ∑ i, AJy.mulVec x i ^ 2 := by
        dsimp only [AJy] at hAJy_t
        simp_rw [hgqy_J, hp_t, he_t, hAJy_t]
        have hcross : ∑ i, e i * AJy.mulVec x i = 0 := by
          rw [← dot_mulVec_symm (hAyT (J.mulVec y)), hAye]; simp
        set pJ := ∑ s, J.mulVec y s * pform A s x
        have hex : ∑ i, (-pJ * e i - 2 * t * AJy.mulVec x i) ^ 2 =
            pJ ^ 2 * (∑ i, e i * e i) + 4 * pJ * t * (∑ i, e i * AJy.mulVec x i) +
            4 * t ^ 2 * ∑ i, AJy.mulVec x i ^ 2 := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hex, he1, hcross]; ring
      rw [hgq_sq, hnx_t] at h
      dsimp only [Ay] at hAy_t hAy2_t
      simp_rw [hp_t, hAx_t, hAy_t, hAy2_t] at h
      have hAy_eq : ∀ i, ∑ j, Ay i j * x j = Ay.mulVec x i := fun _ => rfl
      simp_rw [hAy_eq]; linarith
    obtain ⟨c0, _, c2⟩ := poly2_zero hpoly
    exact ⟨by linarith, c0⟩
  have hsq : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y = Ay_of A (J.mulVec y) * Ay_of A (J.mulVec y) := by
    intro y
    set Ay := Ay_of A y; set AJy := Ay_of A (J.mulVec y)
    refine symm_mat_eq_of_quad
      (by rw [Matrix.transpose_mul, hAyT]) (by rw [Matrix.transpose_mul, hAyT]) fun x => ?_
    set c := ∑ i, e i * x i
    set xp : Fin 21 → ℝ := fun i => x i - c * e i
    have hxpe : ∑ i, e i * xp i = 0 := by
      simp only [xp, mul_sub, Finset.sum_sub_distrib]
      have : ∑ i, e i * (c * e i) = c * ∑ i, e i * e i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, he1]; dsimp only [c]; ring
    have h1 := (hOT42_split y xp hxpe).1
    have hdec : x = xp + c • e := by ext i; simp [xp]
    have hAyx : Ay.mulVec x = Ay.mulVec xp := by rw [hdec, Matrix.mulVec_add, Matrix.mulVec_smul, hAye, smul_zero, add_zero]
    have hAJyx : AJy.mulVec x = AJy.mulVec xp := by rw [hdec, Matrix.mulVec_add, Matrix.mulVec_smul, hAye, smul_zero, add_zero]
    have hq_eq : ∀ (M : Matrix (Fin 21) (Fin 21) ℝ), M.transpose = M →
        ∑ i, ∑ j, (M * M) i j * x i * x j = ∑ i, M.mulVec x i ^ 2 := fun M hMT => by
      have : ∑ i, M.mulVec x i ^ 2 = ∑ i, x i * (M * M).mulVec x i := by
        simp_rw [sq]; rw [dot_mulVec_symm hMT x (M.mulVec x), Matrix.mulVec_mulVec]
      rw [this]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq_eq Ay (hAyT y), hq_eq AJy (hAyT (J.mulVec y)), hAyx, hAJyx, h1]
  have h06_perp : ∀ x : Fin 21 → ℝ, ∑ i, e i * x i = 0 →
      (∑ i : Fin 21, (∑ s : Fin 10, pform A s x * ∑ j, A s i j * x j) ^ 2) =
      (∑ i, x i * x i) * ∑ s : Fin 10, pform A s x ^ 2 := by
    intro x hxe
    have h := h06 x
    have hq0 : ∀ s, qform Q s x = 0 := fun s => by rw [hqJ, hxe, zero_mul]
    simp_rw [hq0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add] at h
    exact h
  -- 3) P_-(y) A_z P_+(y) = 0 for unit y and z perp y, J y
  have hPmAzPp : ∀ y z : Fin 10 → ℝ, ∑ s, y s * y s = 1 → ∑ s, y s * z s = 0 → ∑ s, J.mulVec y s * z s = 0 →
      (Ay_of A y * Ay_of A y - Ay_of A y) * Ay_of A z * (Ay_of A y * Ay_of A y + Ay_of A y) = 0 := by
    intro y z hy hyz hJyz
    set A0 := Ay_of A y
    have hA03 : A0 * A0 * A0 = A0 := by have h := hAy3 y; rw [hy, one_smul] at h; exact h
    have hA0Tr : A0.trace = 0 := by
      simp only [A0, Ay_of, Matrix.trace_sum]
      exact Finset.sum_eq_zero fun s _ => by rw [Matrix.trace_smul, hATr s, smul_zero]
    have hA02Tr : (A0 * A0).trace = 12 := by have h := hAy2Tr y; rw [hy, mul_one] at h; exact h
    let sp := mkSpecProj (hAyT y) hA03 hA0Tr hA02Tr
    have hJy_norm : ∑ s, J.mulVec y s * J.mulVec y s = 1 := by
      have : ∑ s, J.mulVec y s * J.mulVec y s = -∑ s, y s * (J * J).mulVec y s := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_; rw [hJsk b a]; ring
      rw [this, hJ2, Matrix.neg_mulVec, Matrix.one_mulVec]
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg, hy]
    have hJy_orth : ∑ s, y s * J.mulVec y s = 0 := by
      have hsw : ∑ s, y s * J.mulVec y s = -∑ s, y s * J.mulVec y s := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hJsk b a]; ring
      linarith
    -- Build orthogonal R with col 0 = y!
    obtain ⟨R, hRorth, hR0⟩ := exists_orth10_sending_e0 hy
    let At : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ := fun r => ∑ s, R s r • A s
    have hAt0 : At 0 = A0 := by simp only [At, A0, Ay_of]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
    have hAtT : ∀ r, (At r).transpose = At r := fun r => by
      simp only [At, Matrix.transpose_sum, Matrix.transpose_smul]
      exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
    have hR_orth0 : ∀ t : Fin 10, t ≠ 0 → ∑ s, y s * R s t = 0 := by
      intro t ht; have h := congrFun (congrFun hRorth 0) t
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ht.symm, ite_false] at h
      rw [← h]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
    -- Show from OT-42-perp at x = xp + x0 (x0 in V0 perp e) that 2 sum_{t=1}^9 <At t x0, xp>^2 = |x0|^2 |xp|^2
    have hsum_At : ∀ (xp x0 : Fin 21 → ℝ), sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 → ∑ i, e i * x0 i = 0 →
        2 * ∑ t : Fin 9, (∑ i, ((At t.succ).mulVec x0 i) * xp i) ^ 2 = (∑ i, x0 i * x0 i) * ∑ i, xp i * xp i := by
      intro xp x0 hxp hx0 hx0e
      have hxpe : ∑ i, e i * xp i = 0 := by
        rw [← hxp, ← sp.hA0Pp, ← Matrix.mulVec_mulVec, ← dot_mulVec_symm (hAyT y), hAye]; simp
      have hxe : ∑ i, e i * (xp + x0) i = 0 := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hxpe, hx0e, add_zero]
      have hOT := (hOT42_split y (xp + x0) hxe).2
      rw [hy, mul_one] at hOT
      set x := xp + x0
      have hpt : ∀ t, pform At t x = ∑ s, R s t * pform A s x := fun t => by
        simp only [pform, At, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hAt_mv : ∀ t i, (At t).mulVec x i = ∑ s, R s t * ∑ j, A s i j * x j := fun t i => by
        simp only [At, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
      have hrot_dot : ∀ (w : Fin 21 → ℝ) (t : Fin 10),
          ∑ i, ((At t).mulVec x i) * w i = ∑ s, R s t * (∑ i, (∑ j, A s i j * x j) * w i) := fun w t => by
        simp_rw [hAt_mv]; conv_lhs => arg 2; ext i; rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hrot1 : ∑ s : Fin 10, pform A s x ^ 2 = ∑ t : Fin 10, pform At t x ^ 2 := by
        simp_rw [sq, hpt, orth10_sum_cols hRorth]
      have hrot2 : ∑ s : Fin 10, pform A s x * (∑ i, (∑ j, A s i j * x j) * (∑ j, (A0 * A0) i j * x j)) =
          ∑ t : Fin 10, pform At t x * (∑ i, ((At t).mulVec x i) * ((A0 * A0).mulVec x i)) := by
        have hdt : ∀ t, ∑ i, ((At t).mulVec x i) * ((A0 * A0).mulVec x i) =
            ∑ s, R s t * (∑ i, (∑ j, A s i j * x j) * (∑ j, (A0 * A0) i j * x j)) :=
          fun t => hrot_dot ((A0 * A0).mulVec x) t
        simp_rw [hpt, hdt, orth10_sum_cols hRorth]
      have hrot3 : ∑ s : Fin 10, (∑ i, (∑ j, A s i j * x j) * (∑ j, A0 i j * x j)) ^ 2 =
          ∑ t : Fin 10, (∑ i, ((At t).mulVec x i) * (A0.mulVec x i)) ^ 2 := by
        have hdt : ∀ t, ∑ i, ((At t).mulVec x i) * (A0.mulVec x i) =
            ∑ s, R s t * (∑ i, (∑ j, A s i j * x j) * (∑ j, A0 i j * x j)) :=
          fun t => hrot_dot (A0.mulVec x) t
        simp_rw [sq, hdt, orth10_sum_cols hRorth]
      have hpy_eq : ∑ s, y s * pform A s x = pform At 0 x := by
        rw [hpt 0]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
      -- Also p_{Jy}(x) = 0!
      have hpJy0 : ∑ s, J.mulVec y s * pform A s x = 0 := by
        have h1 : ∑ s, J.mulVec y s * pform A s x = ∑ i, ∑ j, Ay_of A (J.mulVec y) i j * x i * x j := by
          simp only [pform, Ay_of, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        have hAJyx0 : (Ay_of A (J.mulVec y)).mulVec x0 = 0 := by
          have hnorm : ∑ i, (Ay_of A (J.mulVec y)).mulVec x0 i ^ 2 = 0 := by
            have h0 : ∑ i, (Ay_of A (J.mulVec y)).mulVec x0 i ^ 2 = ∑ i, x0 i * (A0 * A0).mulVec x0 i := by
              rw [hsq y]; simp_rw [sq]
              rw [dot_mulVec_symm (hAyT (J.mulVec y)), Matrix.mulVec_mulVec]
            have hA0x0 : (A0 * A0).mulVec x0 = 0 := by
              rw [← hx0, Matrix.mulVec_mulVec, Matrix.mul_assoc, sp.hA0P0, Matrix.mul_zero, Matrix.zero_mulVec]
            rw [h0, hA0x0]; simp
          ext i; exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 hnorm i (Finset.mem_univ i))
        have hp_j_p : ∑ i, ∑ j, Ay_of A (J.mulVec y) i j * xp i * xp j = 0 :=
          pform_diag_zero sp.hPpT (polar_blocks A hAT hAy3 y hy sp (J.mulVec y) hJy_orth).1.1 xp hxp
        have h2 : ∑ i, ∑ j, Ay_of A (J.mulVec y) i j * x i * x j =
            ∑ i, ∑ j, Ay_of A (J.mulVec y) i j * xp i * xp j +
            2 * ∑ i, (Ay_of A (J.mulVec y)).mulVec x0 i * xp i +
            ∑ i, x0 i * (Ay_of A (J.mulVec y)).mulVec x0 i := by
          have : x = xp + x0 := rfl
          rw [this, pform_add_symm (hAyT (J.mulVec y))]
          have hmv : ∑ i, (Ay_of A (J.mulVec y)).mulVec xp i * x0 i = ∑ i, (Ay_of A (J.mulVec y)).mulVec x0 i * xp i := by
            rw [dot_mulVec_symm (hAyT (J.mulVec y))]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          have hq : ∑ i, ∑ j, Ay_of A (J.mulVec y) i j * x0 i * x0 j = ∑ i, x0 i * (Ay_of A (J.mulVec y)).mulVec x0 i := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
          rw [hmv, hq]
        rw [h2, hp_j_p, hAJyx0]; simp
      have hA0x : A0.mulVec x = xp := by
        rw [Matrix.mulVec_add, ← hxp, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          sp.hA0Pp, sp.hA0P0, Matrix.zero_mulVec, add_zero, hxp]
      have hA02x : (A0 * A0).mulVec x = xp := by
        rw [← Matrix.mulVec_mulVec, hA0x, ← hxp, Matrix.mulVec_mulVec, sp.hA0Pp, hxp]
      have hxp_x0 : ∑ i, xp i * x0 i = 0 := by
        rw [← hxp, ← hx0, dot_mulVec_symm sp.hPpT xp, Matrix.mulVec_mulVec, sp.hPp0, Matrix.zero_mulVec]; simp
      have hnx : ∑ i, x i * x i = (∑ i, xp i * xp i) + ∑ i, x0 i * x0 i := by
        have hex : ∑ i, (xp i + x0 i) * (xp i + x0 i) =
            (∑ i, xp i * xp i) + 2 * (∑ i, xp i * x0 i) + ∑ i, x0 i * x0 i := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        simpa only [x, Pi.add_apply, hex, hxp_x0] using by ring
      have hp0_val : pform At 0 x = ∑ i, xp i * xp i := by
        have h1 : pform At 0 x = ∑ i, x i * A0.mulVec x i := by
          simp only [pform, hAt0, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h1, hA0x]; simp only [x, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have h2 : ∑ i, x0 i * xp i = 0 := by rw [← hxp_x0]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [h2, add_zero]
      have hp_dp : ∀ t : Fin 10, t ≠ 0 → pform At t xp = 0 := fun t ht =>
        pform_diag_zero sp.hPpT (polar_blocks A hAT hAy3 y hy sp (fun s => R s t) (hR_orth0 t ht)).1.1 xp hxp
      have hp_d0 : ∀ t : Fin 10, t ≠ 0 → pform At t x0 = 0 := fun t ht =>
        pform_diag_zero sp.hP0T (polar_blocks A hAT hAy3 y hy sp (fun s => R s t) (hR_orth0 t ht)).1.2.2 x0 hx0
      have hpt_val : ∀ t : Fin 9, pform At t.succ x = 2 * ∑ i, ((At t.succ).mulVec x0 i) * xp i := fun t => by
        rw [show x = x0 + xp from add_comm xp x0]
        change ∑ i, ∑ j, At t.succ i j * (x0 + xp) i * (x0 + xp) j = _
        rw [pform_add_symm (hAtT t.succ)]
        rw [show ∑ i, ∑ j, At t.succ i j * x0 i * x0 j = 0 from hp_d0 t.succ (Fin.succ_ne_zero t),
          show ∑ i, ∑ j, At t.succ i j * xp i * xp j = 0 from hp_dp t.succ (Fin.succ_ne_zero t)]; ring
      have hdot_t : ∀ t : Fin 9, ∑ i, ((At t.succ).mulVec x i) * xp i = ∑ i, ((At t.succ).mulVec x0 i) * xp i := fun t => by
        have hpp0 : ∑ i, ((At t.succ).mulVec xp i) * xp i = 0 := by
          have := hp_dp t.succ (Fin.succ_ne_zero t)
          have h1 : ∑ i, ((At t.succ).mulVec xp i) * xp i = pform At t.succ xp := by
            simp only [pform, Matrix.mulVec, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          linarith
        simp only [x, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hpp0, zero_add]
      have hA0x_norm : ∑ i, (∑ j, A0 i j * x j) ^ 2 = ∑ i, xp i * xp i := by
        change ∑ i, (A0.mulVec x i) ^ 2 = _; rw [hA0x]; refine Finset.sum_congr rfl fun i _ => sq (xp i)
      rw [hpy_eq, hpJy0, hrot1, hrot2, hrot3] at hOT
      rw [hA0x, hA02x, hnx, hp0_val, hA0x_norm] at hOT
      rw [Fin.sum_univ_succ (f := fun t => pform At t x ^ 2),
        Fin.sum_univ_succ (f := fun t => pform At t x * ∑ i, (At t).mulVec x i * xp i),
        Fin.sum_univ_succ (f := fun t => (∑ i, (At t).mulVec x i * xp i) ^ 2)] at hOT
      rw [hp0_val, show ∑ i, ((At 0).mulVec x i) * xp i = ∑ i, xp i * xp i from by rw [hAt0, hA0x]] at hOT
      simp_rw [hpt_val, hdot_t] at hOT
      have hs1 : ∑ t : Fin 9, (2 * ∑ i, ((At t.succ).mulVec x0 i) * xp i) ^ 2 =
          4 * ∑ t : Fin 9, (∑ i, ((At t.succ).mulVec x0 i) * xp i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      have hs2 : ∑ t : Fin 9, (2 * ∑ i, ((At t.succ).mulVec x0 i) * xp i) * (∑ i, ((At t.succ).mulVec x0 i) * xp i) =
          2 * ∑ t : Fin 9, (∑ i, ((At t.succ).mulVec x0 i) * xp i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [hs1, hs2] at hOT; linarith
    -- Take double trace over P0' = P0 - e e^T (trace 8) and Pp (trace 6):
    -- sum_{t=1}^9 2 * tr(Pp At t P0 At t Pp) = 8 * 6 = 48.
    -- Meanwhile by polar_blocks, for each t, tr(Pp At t Pm At t Pp) + 2 tr(Pp At t P0 At t Pp) = 6,
    -- so sum_{t=1}^9 tr(Pp At t Pm At t Pp) = 54 - 48 = 6.
    -- And for u = J y, tr(Pp A_{Jy} Pm A_{Jy} Pp) = tr(Pp A_{Jy}^2 Pp) = tr(Pp A_0^2 Pp) = 6!
    -- Therefore for z perp y, Jy, tr(Pp A_z Pm A_z Pp) = 0, so Pm A_z Pp = 0!
    set P0p : Matrix (Fin 21) (Fin 21) ℝ := sp.P0 - Matrix.vecMulVec e e
    have hP0e : sp.P0.mulVec e = e := by
      have : sp.P0 = 1 - A0 * A0 := by
        have := sp.hPsum; rw [← sp.hA02_eq] at this; ext i j
        have hij := congrFun (congrFun this i) j; simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linarith
      rw [this, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hAye, Matrix.mulVec_zero, sub_zero]
    have hP0pT : P0p.transpose = P0p := by
      simp [P0p, Matrix.transpose_sub, sp.hP0T, Matrix.transpose_vecMulVec]
    have hP0p_sq : P0p * P0p = P0p := by
      have h1 : sp.P0 * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
        ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        have : ∑ k, sp.P0 i k * (e k * e j) = sp.P0.mulVec e i * e j := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, hP0e]
      have h2 : Matrix.vecMulVec e e * sp.P0 = Matrix.vecMulVec e e := by
        have := congrArg Matrix.transpose h1
        simpa [Matrix.transpose_mul, sp.hP0T, Matrix.transpose_vecMulVec] using this
      have h3 : Matrix.vecMulVec e e * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
        ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        have : ∑ k, e i * e k * (e k * e j) = e i * e j * ∑ k, e k * e k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, he1, mul_one]
      simp only [P0p, Matrix.sub_mul, Matrix.mul_sub, sp.hP0_sq, h1, h2, h3]; abel
    have hP0p_tr : P0p.trace = 8 := by
      have hP0tr : sp.P0.trace = 9 := by
        have := sp.hPsum; rw [← sp.hA02_eq] at this
        have ht := congrArg Matrix.trace this
        rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, hA02Tr] at ht; norm_num at ht; linarith
      have het : (Matrix.vecMulVec e e).trace = 1 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]; exact he1
      rw [Matrix.trace_sub, hP0tr, het]; norm_num
    have hPptr : sp.Pp.trace = 6 := by
      have h1 : sp.Pp = (1 / 2 : ℝ) • (A0 * A0 + A0) := by
        ext i j; have e1 := congrFun (congrFun sp.hA0_eq i) j; have e2 := congrFun (congrFun sp.hA02_eq i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢; linarith
      rw [h1, Matrix.trace_smul, Matrix.trace_add, hA02Tr, hA0Tr, smul_eq_mul]; norm_num
    -- Double trace identity for each (a, b) using columns of Pp and P0p:
    have hP0_P0p : sp.P0 * P0p = P0p := by
      have h1 : sp.P0 * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
        ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        have : ∑ k, sp.P0 i k * (e k * e j) = sp.P0.mulVec e i * e j := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, hP0e]
      simp only [P0p, Matrix.mul_sub, sp.hP0_sq, h1]
    have htr_sum : 2 * ∑ t : Fin 9, (sp.Pp * At t.succ * sp.P0 * At t.succ * sp.Pp).trace = 48 := by
      have hper : ∀ (a b : Fin 21),
          2 * ∑ t : Fin 9, (∑ i, ((At t.succ).mulVec (P0p.mulVec (Pi.single b 1)) i) * (sp.Pp.mulVec (Pi.single a 1) i)) ^ 2 =
          P0p b b * sp.Pp a a := by
        intro a b
        have hxp : sp.Pp.mulVec (sp.Pp.mulVec (Pi.single a 1)) = sp.Pp.mulVec (Pi.single a 1) := by
          rw [Matrix.mulVec_mulVec, sp.hPp_sq]
        have hx0 : sp.P0.mulVec (P0p.mulVec (Pi.single b 1)) = P0p.mulVec (Pi.single b 1) := by
          rw [Matrix.mulVec_mulVec, hP0_P0p]
        have hx0e : ∑ i, e i * P0p.mulVec (Pi.single b 1) i = 0 := by
          rw [← dot_mulVec_symm hP0pT]
          have hP0pe : P0p.mulVec e = 0 := by
            simp only [P0p, Matrix.sub_mulVec, hP0e]
            ext i; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
            have : ∑ j, e i * e j * e j = e i * ∑ j, e j * e j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [this, he1, mul_one, sub_self]
          rw [hP0pe]; simp
        have h := hsum_At (sp.Pp.mulVec (Pi.single a 1)) (P0p.mulVec (Pi.single b 1)) hxp hx0 hx0e
        have hna : ∑ i, sp.Pp.mulVec (Pi.single a 1) i * sp.Pp.mulVec (Pi.single a 1) i = sp.Pp a a := by
          rw [dot_idemp_sq sp.hPpT sp.hPp_sq]
          rw [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hnb : ∑ i, P0p.mulVec (Pi.single b 1) i * P0p.mulVec (Pi.single b 1) i = P0p b b := by
          rw [dot_idemp_sq hP0pT hP0p_sq]
          rw [Finset.sum_eq_single b (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hna, hnb] at h; exact h
      have hsum_ab := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) =>
        Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => hper a b
      have hR : ∑ a : Fin 21, ∑ b : Fin 21, P0p b b * sp.Pp a a = 48 := by
        have : ∑ a : Fin 21, ∑ b : Fin 21, P0p b b * sp.Pp a a = P0p.trace * sp.Pp.trace := by
          simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum]
        rw [this, hP0p_tr, hPptr]; norm_num
      have hL : ∀ t : Fin 9,
          ∑ a : Fin 21, ∑ b : Fin 21, (∑ i, ((At t.succ).mulVec (P0p.mulVec (Pi.single b 1)) i) * (sp.Pp.mulVec (Pi.single a 1) i)) ^ 2 =
          (sp.Pp * At t.succ * sp.P0 * At t.succ * sp.Pp).trace := by
        intro t
        have hent : ∀ a b, ∑ i, ((At t.succ).mulVec (P0p.mulVec (Pi.single b 1)) i) * (sp.Pp.mulVec (Pi.single a 1) i) =
            (sp.Pp * At t.succ * P0p) a b := fun a b => by
          rw [← dot_mulVec_symm sp.hPpT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          rw [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.mul_assoc]
        simp_rw [hent]
        have hM : (sp.Pp * At t.succ * P0p) * (sp.Pp * At t.succ * P0p).transpose = sp.Pp * At t.succ * sp.P0 * At t.succ * sp.Pp := by
          have hP0p_At : At t.succ * P0p = At t.succ * sp.P0 := by
            have h1 : At t.succ * Matrix.vecMulVec e e = 0 := by
              ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
              have : ∑ k, At t.succ i k * (e k * e j) = (At t.succ).mulVec e i * e j := by
                simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
              have hAte : (At t.succ).mulVec e = 0 := by
                simp only [At, Matrix.sum_mulVec, Matrix.smul_mulVec]
                exact Finset.sum_eq_zero fun s _ => by rw [hAe s, smul_zero]
              rw [this, hAte]; simp
            simp only [P0p, Matrix.mul_sub, h1, sub_zero]
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hP0pT, hAtT, sp.hPpT]
          calc sp.Pp * At t.succ * P0p * (P0p * (At t.succ * sp.Pp))
              = sp.Pp * (At t.succ * (P0p * P0p)) * At t.succ * sp.Pp := by simp only [Matrix.mul_assoc]
            _ = sp.Pp * (At t.succ * P0p) * At t.succ * sp.Pp := by rw [hP0p_sq]
            _ = sp.Pp * At t.succ * sp.P0 * At t.succ * sp.Pp := by rw [hP0p_At]; simp only [Matrix.mul_assoc]
        rw [← hM]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      have hsw : ∑ a : Fin 21, ∑ b : Fin 21, 2 * ∑ t : Fin 9,
            (∑ i, ((At t.succ).mulVec (P0p.mulVec (Pi.single b 1)) i) * (sp.Pp.mulVec (Pi.single a 1) i)) ^ 2 =
          2 * ∑ t : Fin 9, (sp.Pp * At t.succ * sp.P0 * At t.succ * sp.Pp).trace := by
        simp_rw [← hL, Finset.mul_sum]; conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [← hsw, hsum_ab, hR]
    -- Trace of polar_blocks for any u perp y: tr(Pp Au Pm Au Pp) + 2 tr(Pp Au P0 Au Pp) = 6 |u|^2
    have hpol_tr : ∀ u : Fin 10 → ℝ, ∑ s, y s * u s = 0 →
        (sp.Pp * Ay_of A u * sp.Pm * Ay_of A u * sp.Pp).trace +
        2 * (sp.Pp * Ay_of A u * sp.P0 * Ay_of A u * sp.Pp).trace = 6 * ∑ s, u s * u s := by
      intro u huy
      have hper : ∀ a : Fin 21,
          (∑ i, sp.Pm.mulVec ((Ay_of A u).mulVec (sp.Pp.mulVec (Pi.single a 1))) i ^ 2) +
          2 * (∑ i, sp.P0.mulVec ((Ay_of A u).mulVec (sp.Pp.mulVec (Pi.single a 1))) i ^ 2) =
          (∑ s, u s * u s) * sp.Pp a a := by
        intro a
        have h := (polar_blocks A hAT hAy3 y hy sp u huy).2.1 (sp.Pp.mulVec (Pi.single a 1)) (by rw [Matrix.mulVec_mulVec, sp.hPp_sq])
        have hna : ∑ i, sp.Pp.mulVec (Pi.single a 1) i * sp.Pp.mulVec (Pi.single a 1) i = sp.Pp a a := by
          rw [dot_idemp_sq sp.hPpT sp.hPp_sq]
          rw [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hna] at h; exact h
      have htr_Q : ∀ (Q : Matrix (Fin 21) (Fin 21) ℝ), Q.transpose = Q → Q * Q = Q →
          ∑ a : Fin 21, ∑ i, Q.mulVec ((Ay_of A u).mulVec (sp.Pp.mulVec (Pi.single a 1))) i ^ 2 =
          (sp.Pp * Ay_of A u * Q * Ay_of A u * sp.Pp).trace := by
        intro Q hQT hQsq
        have h1 : ∀ a, ∑ i, Q.mulVec ((Ay_of A u).mulVec (sp.Pp.mulVec (Pi.single a 1))) i ^ 2 =
            (sp.Pp * Ay_of A u * Q * Ay_of A u * sp.Pp) a a := fun a => by
          simp_rw [sq]; rw [dot_idemp_sq hQT hQsq, dot_mulVec_symm (hAyT u), dot_mulVec_symm sp.hPpT]
          rw [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
          simp only [Pi.single_eq_same, one_mul]
          rw [show sp.Pp.mulVec ((Ay_of A u).mulVec (Q.mulVec ((Ay_of A u).mulVec (sp.Pp.mulVec (Pi.single a 1))))) a =
              (sp.Pp * Ay_of A u * Q * Ay_of A u * sp.Pp).mulVec (Pi.single a 1) a by
            simp only [← Matrix.mulVec_mulVec]]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        simp_rw [h1]; rfl
      have hsum := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hper a
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        htr_Q sp.Pm sp.hPmT sp.hPm_sq, htr_Q sp.P0 sp.hP0T sp.hP0_sq] at hsum
      change _ = (∑ s, u s * u s) * sp.Pp.trace at hsum
      rw [hPptr] at hsum; linarith
    -- Therefore sum_{t=1}^9 tr(Pp At t Pm At t Pp) = 6
    have hsum_alpha : ∑ t : Fin 9, (sp.Pp * At t.succ * sp.Pm * At t.succ * sp.Pp).trace = 6 := by
      have hper : ∀ t : Fin 9, (sp.Pp * At t.succ * sp.Pm * At t.succ * sp.Pp).trace +
          2 * (sp.Pp * At t.succ * sp.P0 * At t.succ * sp.Pp).trace = 6 := by
        intro t
        have hcol : ∑ s, R s t.succ * R s t.succ = 1 := by
          have h := congrFun (congrFun hRorth t.succ) t.succ
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using h
        have h := hpol_tr (fun s => R s t.succ) (hR_orth0 t.succ (Fin.succ_ne_zero t))
        rw [hcol, mul_one] at h; exact h
      have htot := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hper t
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htot
      norm_num at htot; linarith
    -- Now prove tr(Pp Az Pm Az Pp) = 0 for z perp y, Jy by comparing quadratic form on y^perp!
    -- Specifically, pick orthonormal basis of y^perp starting with J y (and z / |z| if z != 0).
    by_cases hz0 : ∑ s, z s * z s = 0
    · have hz : ∀ s, z s = 0 := fun s => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg _).1 hz0 s (Finset.mem_univ s))
      have hAz0 : Ay_of A z = 0 := by simp [Ay_of, hz]
      rw [hAz0]; simp
    · have hzpos : 0 < ∑ s, z s * z s :=
        lt_of_le_of_ne (Finset.sum_nonneg fun s _ => mul_self_nonneg _) (Ne.symm hz0)
      set rz := Real.sqrt (∑ s, z s * z s)
      have hrz2 : rz ^ 2 = ∑ s, z s * z s := Real.sq_sqrt hzpos.le
      set zu : Fin 10 → ℝ := rz⁻¹ • z
      have hzu1 : ∑ s, zu s * zu s = 1 := by
        have : ∑ s, (rz⁻¹ * z s) * (rz⁻¹ * z s) = (rz ^ 2)⁻¹ * ∑ s, z s * z s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        simp only [zu, Pi.smul_apply, smul_eq_mul, this, hrz2, inv_mul_cancel₀ hzpos.ne']
      -- Gram matrix K on R^9 (coords of y^perp via R): K_{p,q} = tr(Pp At p.succ Pm At q.succ Pp)
      -- K is PSD with tr(K) = 6, and for v1 = R^T (J y) (unit in R^9), v1^T K v1 = 6!
      -- Hence for any v2 perp v1, v2^T K v2 = 0!
      set v1 : Fin 9 → ℝ := fun t => ∑ s, R s t.succ * J.mulVec y s
      set v2 : Fin 9 → ℝ := fun t => ∑ s, R s t.succ * zu s
      have hv1_norm : ∑ t : Fin 9, v1 t ^ 2 = 1 := by
        have h := orth10_sum_cols hRorth (J.mulVec y) (J.mulVec y)
        rw [Fin.sum_univ_succ] at h
        have h0 : ∑ s, R s 0 * J.mulVec y s = 0 := by
          rw [show ∑ s, R s 0 * J.mulVec y s = ∑ s, y s * J.mulVec y s from
            Finset.sum_congr rfl fun s _ => by rw [hR0 s]]; exact hJy_orth
        rw [h0, mul_zero, zero_add, hJy_norm] at h
        simpa only [v1, sq] using h
      have hv2_norm : ∑ t : Fin 9, v2 t ^ 2 = 1 := by
        have h := orth10_sum_cols hRorth zu zu
        rw [Fin.sum_univ_succ] at h
        have h0 : ∑ s, R s 0 * zu s = 0 := by
          have : ∑ s, R s 0 * zu s = rz⁻¹ * ∑ s, y s * z s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by simp [zu, hR0 s]; ring
          rw [this, hyz, mul_zero]
        rw [h0, mul_zero, zero_add, hzu1] at h
        simpa only [v2, sq] using h
      have hv12 : ∑ t : Fin 9, v1 t * v2 t = 0 := by
        have h := orth10_sum_cols hRorth (J.mulVec y) zu
        rw [Fin.sum_univ_succ] at h
        have h0 : ∑ s, R s 0 * J.mulVec y s = 0 := by
          rw [show ∑ s, R s 0 * J.mulVec y s = ∑ s, y s * J.mulVec y s from
            Finset.sum_congr rfl fun s _ => by rw [hR0 s]]; exact hJy_orth
        have hr : ∑ s, J.mulVec y s * zu s = 0 := by
          have : ∑ s, J.mulVec y s * zu s = rz⁻¹ * ∑ s, J.mulVec y s * z s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by simp [zu]; ring
          rw [this, hJyz, mul_zero]
        rw [h0, zero_mul, zero_add, hr] at h; exact h
      -- Express Ay_of A (J y) and Ay_of A zu in terms of At t.succ:
      have hAJy_exp : Ay_of A (J.mulVec y) = ∑ t : Fin 9, v1 t • At t.succ := by
        ext i j; simp only [Ay_of, At, v1, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have h0 : (∑ s, R s 0 * J.mulVec y s) * ∑ r, R r 0 * A r i j = 0 := by
          have : ∑ s, R s 0 * J.mulVec y s = 0 := by
            rw [show ∑ s, R s 0 * J.mulVec y s = ∑ s, y s * J.mulVec y s from
              Finset.sum_congr rfl fun s _ => by rw [hR0 s]]; exact hJy_orth
          rw [this, zero_mul]
        have hfull : ∑ t : Fin 10, (∑ s, R s t * J.mulVec y s) * (∑ r, R r t * A r i j) =
            ∑ s, J.mulVec y s * A s i j := orth10_sum_cols hRorth (J.mulVec y) (fun r => A r i j)
        rw [Fin.sum_univ_succ, h0, zero_add] at hfull
        exact hfull.symm
      have hAzu_exp : Ay_of A zu = ∑ t : Fin 9, v2 t • At t.succ := by
        ext i j; simp only [Ay_of, At, v2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have h0 : (∑ s, R s 0 * zu s) * ∑ r, R r 0 * A r i j = 0 := by
          have : ∑ s, R s 0 * zu s = rz⁻¹ * ∑ s, y s * z s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by simp [zu, hR0 s]; ring
          rw [this, hyz, mul_zero, zero_mul]
        have hfull : ∑ t : Fin 10, (∑ s, R s t * zu s) * (∑ r, R r t * A r i j) =
            ∑ s, zu s * A s i j := orth10_sum_cols hRorth zu (fun r => A r i j)
        rw [Fin.sum_univ_succ, h0, zero_add] at hfull
        exact hfull.symm
      -- For any matrix M = Pm * At t.succ * Pp, note tr(Pp At t.succ Pm At t.succ Pp) = ||M||_F^2.
      -- For any orthonormal pair v1, v2 in R^9, ||sum v1_t M_t||_F^2 + ||sum v2_t M_t||_F^2 <= sum_t ||M_t||_F^2 = 6!
      have hBessel : ∀ (f : Fin 9 → ℝ), (∑ t, f t * v1 t) ^ 2 + (∑ t, f t * v2 t) ^ 2 ≤ ∑ t, f t ^ 2 := by
        intro f
        set c1 := ∑ t, f t * v1 t; set c2 := ∑ t, f t * v2 t
        have hnn : 0 ≤ ∑ t : Fin 9, (f t - c1 * v1 t - c2 * v2 t) ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
        have hex : ∑ t : Fin 9, (f t - c1 * v1 t - c2 * v2 t) ^ 2 =
            (∑ t, f t ^ 2) - 2 * c1 * (∑ t, f t * v1 t) - 2 * c2 * (∑ t, f t * v2 t) +
            c1 ^ 2 * (∑ t, v1 t ^ 2) + c2 ^ 2 * (∑ t, v2 t ^ 2) + 2 * c1 * c2 * (∑ t, v1 t * v2 t) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hex, hv1_norm, hv2_norm, hv12] at hnn; dsimp only [c1, c2] at hnn; nlinarith
      have hFrob : ∀ (M : Matrix (Fin 21) (Fin 21) ℝ), M.transpose = M →
          ∑ i : Fin 21, ∑ j : Fin 21, (sp.Pm * M * sp.Pp) i j ^ 2 = (sp.Pp * M * sp.Pm * M * sp.Pp).trace := by
        intro M hMT
        have h1 : (sp.Pp * M * sp.Pm * M * sp.Pp).trace = ((sp.Pm * M * sp.Pp).transpose * (sp.Pm * M * sp.Pp)).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, sp.hPpT, hMT, sp.hPmT]
          congr 1; calc sp.Pp * M * sp.Pm * M * sp.Pp
              = sp.Pp * M * (sp.Pm * sp.Pm) * M * sp.Pp := by rw [sp.hPm_sq]
            _ = sp.Pp * (M * sp.Pm) * (sp.Pm * M * sp.Pp) := by simp only [Matrix.mul_assoc]
        rw [h1]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
        rw [Finset.sum_comm]
      have hAJy_norm6 : ∑ i : Fin 21, ∑ j : Fin 21, (sp.Pm * Ay_of A (J.mulVec y) * sp.Pp) i j ^ 2 = 6 := by
        rw [hFrob _ (hAyT (J.mulVec y))]
        -- Pp * AJy * Pm * AJy * Pp = Pp * AJy * (1 - Pp - P0) * AJy * Pp = Pp * AJy^2 * Pp = Pp * A0^2 * Pp = Pp
        have hP0_AJy : sp.P0 * Ay_of A (J.mulVec y) = 0 := by
          have h1 : (sp.P0 * Ay_of A (J.mulVec y)) * (sp.P0 * Ay_of A (J.mulVec y)).transpose = 0 := by
            rw [Matrix.transpose_mul, hAyT, sp.hP0T]
            calc sp.P0 * Ay_of A (J.mulVec y) * (Ay_of A (J.mulVec y) * sp.P0)
                = sp.P0 * (Ay_of A (J.mulVec y) * Ay_of A (J.mulVec y)) * sp.P0 := by simp only [Matrix.mul_assoc]
              _ = sp.P0 * (A0 * A0) * sp.P0 := by rw [← hsq y]
              _ = (sp.P0 * A0) * A0 * sp.P0 := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [sp.hP0A0]; simp
          ext i j; have hi := congrFun (congrFun h1 i) i
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hi
          exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 hi j (Finset.mem_univ j))
        have hPp_AJy_Pp : sp.Pp * Ay_of A (J.mulVec y) * sp.Pp = 0 :=
          (polar_blocks A hAT hAy3 y hy sp (J.mulVec y) hJy_orth).1.1
        have hmat : sp.Pp * Ay_of A (J.mulVec y) * sp.Pm * Ay_of A (J.mulVec y) * sp.Pp = sp.Pp := by
          have hPm_eq : sp.Pm = 1 - sp.Pp - sp.P0 := by
            have := sp.hPsum; ext i j; have hij := congrFun (congrFun this i) j
            simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linarith
          calc sp.Pp * Ay_of A (J.mulVec y) * sp.Pm * Ay_of A (J.mulVec y) * sp.Pp
              = sp.Pp * Ay_of A (J.mulVec y) * (1 - sp.Pp - sp.P0) * Ay_of A (J.mulVec y) * sp.Pp := by rw [hPm_eq]
            _ = sp.Pp * (Ay_of A (J.mulVec y) * Ay_of A (J.mulVec y)) * sp.Pp -
                (sp.Pp * Ay_of A (J.mulVec y) * sp.Pp) * Ay_of A (J.mulVec y) * sp.Pp -
                sp.Pp * Ay_of A (J.mulVec y) * (sp.P0 * Ay_of A (J.mulVec y)) * sp.Pp := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
            _ = sp.Pp * (A0 * A0) * sp.Pp := by rw [← hsq y, hPp_AJy_Pp, hP0_AJy]; simp; rfl
            _ = sp.Pp := by rw [sp.hA02_eq, Matrix.mul_add, Matrix.add_mul, sp.hPp_sq, sp.hPp_sq, sp.hPpm, Matrix.zero_mul, add_zero]
        rw [hmat, hPptr]
      have hAzu_zero_sq : ∑ i : Fin 21, ∑ j : Fin 21, (sp.Pm * Ay_of A zu * sp.Pp) i j ^ 2 = 0 := by
        have hle : (∑ i : Fin 21, ∑ j : Fin 21, (sp.Pm * Ay_of A (J.mulVec y) * sp.Pp) i j ^ 2) +
            (∑ i : Fin 21, ∑ j : Fin 21, (sp.Pm * Ay_of A zu * sp.Pp) i j ^ 2) ≤
            ∑ t : Fin 9, ∑ i : Fin 21, ∑ j : Fin 21, (sp.Pm * At t.succ * sp.Pp) i j ^ 2 := by
          have h1 : ∀ i j, (sp.Pm * Ay_of A (J.mulVec y) * sp.Pp) i j =
              ∑ t : Fin 9, (sp.Pm * At t.succ * sp.Pp) i j * v1 t := fun i j => by
            rw [hAJy_exp, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
            refine Finset.sum_congr rfl fun t _ => by simp [mul_comm]
          have h2 : ∀ i j, (sp.Pm * Ay_of A zu * sp.Pp) i j =
              ∑ t : Fin 9, (sp.Pm * At t.succ * sp.Pp) i j * v2 t := fun i j => by
            rw [hAzu_exp, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
            refine Finset.sum_congr rfl fun t _ => by simp [mul_comm]
          simp_rw [h1, h2]
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin 21, ((∑ j, (∑ t : Fin 9, (sp.Pm * At t.succ * sp.Pp) i j * v1 t) ^ 2) +
                (∑ j, (∑ t : Fin 9, (sp.Pm * At t.succ * sp.Pp) i j * v2 t) ^ 2))
              = ∑ i : Fin 21, ∑ j : Fin 21,
                  ((∑ t : Fin 9, (sp.Pm * At t.succ * sp.Pp) i j * v1 t) ^ 2 +
                   (∑ t : Fin 9, (sp.Pm * At t.succ * sp.Pp) i j * v2 t) ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
            _ ≤ ∑ i : Fin 21, ∑ j : Fin 21, ∑ t : Fin 9, (sp.Pm * At t.succ * sp.Pp) i j ^ 2 :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hBessel _
            _ = ∑ t : Fin 9, ∑ i : Fin 21, ∑ j : Fin 21, (sp.Pm * At t.succ * sp.Pp) i j ^ 2 := by
                conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
        have htot6 : ∑ t : Fin 9, ∑ i : Fin 21, ∑ j : Fin 21, (sp.Pm * At t.succ * sp.Pp) i j ^ 2 = 6 := by
          simp_rw [hFrob _ (hAtT _)]; exact hsum_alpha
        have hnn : 0 ≤ ∑ i : Fin 21, ∑ j : Fin 21, (sp.Pm * Ay_of A zu * sp.Pp) i j ^ 2 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
        linarith
      have hPmAzuPp : sp.Pm * Ay_of A zu * sp.Pp = 0 := by
        ext i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg _).1 hAzu_zero_sq i (Finset.mem_univ i)
        exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 hi j (Finset.mem_univ j))
      have hAz_eq : Ay_of A z = rz • Ay_of A zu := by
        ext i j; simp only [Ay_of, zu, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hrz0 : rz ≠ 0 := (Real.sqrt_pos.2 hzpos).ne'
        field_simp [hrz0]
      have hPm_2 : A0 * A0 - A0 = (2 : ℝ) • sp.Pm := by
        ext i j; have e1 := congrFun (congrFun sp.hA0_eq i) j; have e2 := congrFun (congrFun sp.hA02_eq i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢; linarith
      have hPp_2 : A0 * A0 + A0 = (2 : ℝ) • sp.Pp := by
        ext i j; have e1 := congrFun (congrFun sp.hA0_eq i) j; have e2 := congrFun (congrFun sp.hA02_eq i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢; linarith
      rw [hPm_2, hPp_2, hAz_eq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, hPmAzuPp, smul_zero]
  exact ⟨hanti, hsq, fun y x hxe => (hOT42_split y x hxe).2, h06_perp, hPmAzPp⟩



end Helpers

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 T A Q s1 s2 s3 hG hL h0000 h00ij hA hQ hv
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  dsimp only [H3] at h3
  obtain ⟨v, hv⟩ := hv
  have hAT : ∀ s, (A s).transpose = A s := fun s => by
    ext i j; simp only [Matrix.transpose_apply, hA s j i, hA s i j, s3]
  have hQ1 : ∀ a i j k, Q a i j k = Q a j i k := fun a i j k => by rw [hQ, hQ, s2]
  have hQ2 : ∀ a i j k, Q a i j k = Q a i k j := fun a i j k => by rw [hQ, hQ, s3]
  obtain ⟨hAy3, hATr, hAy2Tr, hOT2, hOT5, hOT42, hPQ, h06, hAv⟩ :=
    h1 T A Q v (fun a b c d => ⟨s1 a b c d, s2 a b c d, s3 a b c d⟩) hG hL h0000 h00ij hA hQ hv
  obtain ⟨e, J, he1, hAe, hJT, hJ2, hqJ⟩ :=
    h2 A Q v hAT hQ1 hQ2 hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv
  obtain ⟨hanti, hsq, hOT42p, h06p, hPmAzPp⟩ :=
    from_H1_to_H2_hyps A Q e J hAT hQ1 hQ2 hAy3 hATr hAy2Tr hOT2 hOT42 h06 he1 hAe hJT hJ2 hqJ
  obtain ⟨wp, hwp_sk, hwp_e, hwp_Jy, hwp_syz, hwp_blk⟩ :=
    h3 A e J hAT hAy3 hATr hAy2Tr he1 hAe hJT hJ2 hanti hsq hOT42p h06p hPmAzPp
  refine ⟨fun a s i => J a s * e i + wp a s i, ?_, ?_, ?_⟩
  · intro a s; funext i; simp only [Pi.neg_apply]
    have hJsk : J a s = -J s a := by
      have h := congrFun (congrFun hJT s) a; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact h
    have hws : wp a s i = -wp s a i := congrFun (hwp_sk a s) i
    rw [hJsk, hws]; ring
  · intro a x
    have h1' : ∑ s, (∑ i, (J a s * e i + wp a s i) * x i) * (∑ i, ∑ j, A s i j * x i * x j) =
        (∑ i, e i * x i) * (∑ s, J a s * ∑ i, ∑ j, A s i j * x i * x j) +
        ∑ s, (∑ i, wp a s i * x i) * (∑ i, ∑ j, A s i j * x i * x j) := by
      have hper : ∀ s, (∑ i, (J a s * e i + wp a s i) * x i) * (∑ i, ∑ j, A s i j * x i * x j) =
          (∑ i, e i * x i) * (J a s * ∑ i, ∑ j, A s i j * x i * x j) +
          (∑ i, wp a s i * x i) * (∑ i, ∑ j, A s i j * x i * x j) := fun s => by
        have hin : ∑ i, (J a s * e i + wp a s i) * x i = J a s * (∑ i, e i * x i) + ∑ i, wp a s i * x i := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hin]; ring
      simp_rw [hper, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1', hwp_syz a x, add_zero, hqJ a x]
  · intro y x
    set c := ∑ i, e i * x i
    set xp : Fin 21 → ℝ := fun i => x i - c * e i
    have hxpe : ∑ i, e i * xp i = 0 := by
      simp only [xp, mul_sub, Finset.sum_sub_distrib]
      have : ∑ i, e i * (c * e i) = c * ∑ i, e i * e i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, he1]; dsimp only [c]; ring
    have hnx : ∑ i, x i * x i = c ^ 2 + ∑ i, xp i * xp i := by
      have hdec : ∀ i, x i = xp i + c * e i := fun i => by simp [xp]
      have hex : ∑ i, (xp i + c * e i) * (xp i + c * e i) =
          (∑ i, xp i * xp i) + 2 * c * (∑ i, e i * xp i) + c ^ 2 * ∑ i, e i * e i := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hdec]; rw [hex, hxpe, he1]; ring
    have hAx : ∀ i, ∑ s, y s * ∑ j, A s i j * x j = ∑ s, y s * ∑ j, A s i j * xp j := fun i => by
      refine Finset.sum_congr rfl fun s _ => congrArg (y s * ·) ?_
      change (A s).mulVec x i = (A s).mulVec xp i
      have hdec : x = xp + c • e := by ext j; simp [xp]
      rw [hdec, Matrix.mulVec_add, Matrix.mulVec_smul, hAe s, smul_zero, add_zero]
    have hJy_norm : ∑ s, J.mulVec y s * J.mulVec y s = ∑ s, y s * y s := by
      have hJsk : ∀ a s, J a s = -J s a := fun a s => by
        have h := congrFun (congrFun hJT s) a; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact h
      have : ∑ s, J.mulVec y s * J.mulVec y s = -∑ s, y s * (J * J).mulVec y s := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_; rw [hJsk b a]; ring
      rw [this, hJ2, Matrix.neg_mulVec, Matrix.one_mulVec]
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
    have hw_split : ∀ s, ∑ a, y a * ∑ i, (J a s * e i + wp a s i) * x i =
        -c * J.mulVec y s + ∑ a, y a * ∑ i, wp a s i * xp i := fun s => by
      have hJsk : ∀ a, J a s = -J s a := fun a => by
        have h := congrFun (congrFun hJT s) a; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact h
      have hper : ∀ a, ∑ i, (J a s * e i + wp a s i) * x i = -c * J s a + ∑ i, wp a s i * xp i := fun a => by
        have h1 : ∑ i, (J a s * e i + wp a s i) * x i = J a s * c + ∑ i, wp a s i * x i := by
          simp only [add_mul, Finset.sum_add_distrib, c, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i, wp a s i * x i = ∑ i, wp a s i * xp i := by
          have hdec : ∀ i, x i = xp i + c * e i := fun i => by simp [xp]
          simp_rw [hdec]; simp only [mul_add, Finset.sum_add_distrib]
          have : ∑ i, wp a s i * (c * e i) = c * ∑ i, wp a s i * e i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hwp_e a s, mul_zero, add_zero]
        rw [h1, h2, hJsk a]; ring
      simp_rw [hper, mul_add, Finset.sum_add_distrib]; congr 1
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    have hcross : ∑ s, J.mulVec y s * (∑ a, y a * ∑ i, wp a s i * xp i) = 0 := by
      have : ∑ s, J.mulVec y s * (∑ a, y a * ∑ i, wp a s i * xp i) =
          ∑ i, (∑ a, ∑ s, y a * J.mulVec y s * wp a s i) * xp i := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring
      rw [this]; exact Finset.sum_eq_zero fun i _ => by rw [hwp_Jy y i, zero_mul]
    have hw_sq : ∑ s, (∑ a, y a * ∑ i, (J a s * e i + wp a s i) * x i) ^ 2 =
        c ^ 2 * (∑ s, y s * y s) + ∑ s, (∑ a, y a * ∑ i, wp a s i * xp i) ^ 2 := by
      simp_rw [hw_split]
      have hex : ∑ s, (-c * J.mulVec y s + ∑ a, y a * ∑ i, wp a s i * xp i) ^ 2 =
          c ^ 2 * (∑ s, J.mulVec y s * J.mulVec y s) -
          2 * c * (∑ s, J.mulVec y s * ∑ a, y a * ∑ i, wp a s i * xp i) +
          ∑ s, (∑ a, y a * ∑ i, wp a s i * xp i) ^ 2 := by
        have h1 : c ^ 2 * (∑ s, J.mulVec y s * J.mulVec y s) = ∑ s, c ^ 2 * (J.mulVec y s * J.mulVec y s) := Finset.mul_sum _ _ _
        have h2 : 2 * c * (∑ s, J.mulVec y s * ∑ a, y a * ∑ i, wp a s i * xp i) =
            ∑ s, 2 * c * (J.mulVec y s * ∑ a, y a * ∑ i, wp a s i * xp i) := Finset.mul_sum _ _ _
        rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hex, hJy_norm, hcross]; ring
    simp_rw [hAx]; rw [hw_sq, hnx]
    have hblk := hwp_blk y xp hxpe
    rw [mul_add, mul_comm (∑ s, y s * y s) (c ^ 2)]
    linarith

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

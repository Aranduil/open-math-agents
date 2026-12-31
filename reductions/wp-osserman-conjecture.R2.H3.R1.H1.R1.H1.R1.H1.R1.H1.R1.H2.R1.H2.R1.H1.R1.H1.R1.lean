import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Sub-reduction of anticommuting square-matching pair existence for type (21, 10):
-- * H1: Existence of a singular pair (y, z1, xp, e) with P0(y) M(z1) xp = 0, unit e = (1/2) g(y, xp + M(z1) xp)
--   in V_0(y), orthogonality of C(z) xp and D(z) xm to e, B(z) wp = -(1/2) g(y, wp + V_y(z)),
--   and <V_y(z), e> = -<z1, z> for all z perp y.
-- * H2: Upgrading the single-vector vanishing P0(y) M(z1) xp = 0 (with e and the V_y identity)
--   to full block vanishing P0(y) M(z1) Pp(y) = 0.
-- * Proved here: from P0(y) M(z1) Pp(y) = 0 and the cubic identity M(y)^3 = |y|^2 M(y),
--   polar_blocks21 forces P0(y) M(z1) Pm(y) = 0, hence M(y) M(z1) + M(z1) M(y) = 0 and M(z1)^2 = M(y)^2.
--
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open scoped BigOperators Matrix

/-- Existence of a singular pair (y, z1, xp, e) for type (21, 10) with P0(y) M(z1) xp = 0,
unit vector e = (1/2) g(y, xp + M(z1) xp) in V_0(y), and the V_y block identity. -/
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
 ∃ (y z1 : Fin 10 → ℝ) (xp e : Fin 21 → ℝ),
  let Pp := (1/2 : ℝ) • (M y * M y + M y)
  let Pm := (1/2 : ℝ) • (M y * M y - M y)
  let P0 := 1 - M y * M y
  let xm := M z1 *ᵥ xp
  let Vy z i := ∑ a, ∑ s, z a * y s * v a s i
  dy y y = 1 ∧ dy z1 z1 = 1 ∧ dy y z1 = 0 ∧ dp xp xp = 1 ∧ Pp *ᵥ xp = xp ∧ P0 *ᵥ xm = 0 ∧
  dp e e = 1 ∧ P0 *ᵥ e = e ∧ (∀ i, e i = (1/2 : ℝ) * g y (xp + xm) i) ∧ (∀ i, g y (xp + e) i = 2 * xm i) ∧
  (∀ z, dy y z = 0 → dp (M z *ᵥ xp) e = 0 ∧ dp (M z *ᵥ xm) e = 0 ∧
   dp (M z *ᵥ xp) xm = dy z1 z ∧ dp (Vy z) e = -dy z1 z ∧
   ∀ wp, Pp *ᵥ wp = wp → ∀ i, (Pm *ᵥ (M z *ᵥ wp)) i = -(1/2 : ℝ) * g y (wp + Vy z) i)

/-- Full block vanishing P0(y) M(z1) Pp(y) = 0 from the singular pair (y, z1, xp, e) and
its Ozeki-Takeuchi / V_y identities in type (21, 10). -/
def H2 : Prop :=
 ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
  (v : Fin 10 → Fin 10 → Fin 21 → ℝ) (y z1 : Fin 10 → ℝ) (xp e : Fin 21 → ℝ),
 let p s (x : Fin 21 → ℝ) := ∑ i, ∑ j, A s i j * x i * x j
 let q a (x : Fin 21 → ℝ) := ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k
 let g (y : Fin 10 → ℝ) (x : Fin 21 → ℝ) i := ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)
 let M (y : Fin 10 → ℝ) := ∑ s, y s • A s
 let dy (u w : Fin 10 → ℝ) := ∑ s, u s * w s
 let dp (u w : Fin 21 → ℝ) := ∑ i, u i * w i
 let Pp := (1/2 : ℝ) • (M y * M y + M y)
 let Pm := (1/2 : ℝ) • (M y * M y - M y)
 let P0 := 1 - M y * M y
 let xm := M z1 *ᵥ xp
 let Vy z i := ∑ a, ∑ s, z a * y s * v a s i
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
 dy y y = 1 → dy z1 z1 = 1 → dy y z1 = 0 → dp xp xp = 1 → Pp *ᵥ xp = xp → P0 *ᵥ xm = 0 →
 dp e e = 1 → P0 *ᵥ e = e → (∀ i, e i = (1/2 : ℝ) * g y (xp + xm) i) → (∀ i, g y (xp + e) i = 2 * xm i) →
 (∀ z, dy y z = 0 → dp (M z *ᵥ xp) e = 0 ∧ dp (M z *ᵥ xm) e = 0 ∧
  dp (M z *ᵥ xp) xm = dy z1 z ∧ dp (Vy z) e = -dy z1 z ∧
  ∀ wp, Pp *ᵥ wp = wp → ∀ i, (Pm *ᵥ (M z *ᵥ wp)) i = -(1/2 : ℝ) * g y (wp + Vy z) i) →
 P0 * M z1 * Pp = 0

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

private lemma eq_zero_of_sum_sq_zero {n : ℕ} {x : Fin n → ℝ}
    (h : ∑ i, x i * x i = 0) : x = 0 := by
  funext i
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 h i (Finset.mem_univ i))

private lemma mat_eq_of_mulVec {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ x : Fin n → ℝ, M.mulVec x = N.mulVec x) : M = N := by
  ext i j
  have hx := congrFun (h (Pi.single j 1)) i
  simp only [Matrix.mulVec, dotProduct] at hx
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)] at hx
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)] at hx
  simpa using hx

private def Ay_of (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (y : Fin 10 → ℝ) : Matrix (Fin 21) (Fin 21) ℝ :=
  ∑ s, y s • A s

private lemma anticomm_and_sq_of_P0_M_Pp_zero
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (y z1 : Fin 10 → ℝ)
    (hy : ∑ s, y s * y s = 1) (hz1 : ∑ s, z1 s * z1 s = 1) (hyz1 : ∑ s, y s * z1 s = 0)
    (hC0 : (1 - Ay_of A y * Ay_of A y) * Ay_of A z1 * ((1 / 2 : ℝ) • (Ay_of A y * Ay_of A y + Ay_of A y)) = 0) :
    Ay_of A y * Ay_of A z1 + Ay_of A z1 * Ay_of A y = 0 ∧
    Ay_of A z1 * Ay_of A z1 = Ay_of A y * Ay_of A y := by
  set A0 := Ay_of A y
  set A1 := Ay_of A z1
  have hA0T : A0.transpose = A0 := by
    simp only [A0, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hA1T : A1.transpose = A1 := by
    simp only [A1, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hA03 : A0 * A0 * A0 = A0 := by
    have h := hAy3 y; rw [hy, one_smul] at h; exact h
  have hA03' : A0 * (A0 * A0) = A0 := by rw [← Matrix.mul_assoc, hA03]
  have hA04 : A0 * A0 * (A0 * A0) = A0 * A0 := by
    calc A0 * A0 * (A0 * A0) = (A0 * A0 * A0) * A0 := by simp only [Matrix.mul_assoc]
      _ = A0 * A0 := by rw [hA03]
  let Pp : Matrix (Fin 21) (Fin 21) ℝ := (1 / 2 : ℝ) • (A0 * A0 + A0)
  let Pm : Matrix (Fin 21) (Fin 21) ℝ := (1 / 2 : ℝ) • (A0 * A0 - A0)
  let P0 : Matrix (Fin 21) (Fin 21) ℝ := 1 - A0 * A0
  have hPpT : Pp.transpose = Pp := by simp [Pp, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, hA0T]
  have hPmT : Pm.transpose = Pm := by simp [Pm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hA0T]
  have hP0T : P0.transpose = P0 := by simp [P0, Matrix.transpose_sub, Matrix.transpose_mul, hA0T]
  have hPp_sq : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hA04, hA03', hA03]
    ext i j; simp; ring
  have hPm_sq : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hA04, hA03', hA03]
    ext i j; simp; ring
  have hP0_sq : P0 * P0 = P0 := by
    simp only [P0, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA04]
    ext i j; simp
  have hPsum : Pp + Pm + P0 = 1 := by ext i j; simp [Pp, Pm, P0]; ring
  have hA0_eq : A0 = Pp - Pm := by ext i j; simp [Pp, Pm]; ring
  have hA02_eq : A0 * A0 = Pp + Pm := by ext i j; simp [Pp, Pm]; ring
  have hA0Pp : A0 * Pp = Pp := by simp only [Pp, Matrix.mul_smul, Matrix.mul_add, hA03']; ext i j; simp; ring
  have hPpA0 : Pp * A0 = Pp := by simp only [Pp, Matrix.smul_mul, Matrix.add_mul, hA03]; ext i j; simp; ring
  have hA0Pm : A0 * Pm = -Pm := by simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, hA03']; ext i j; simp; ring
  have hPmA0 : Pm * A0 = -Pm := by simp only [Pm, Matrix.smul_mul, Matrix.sub_mul, hA03]; ext i j; simp; ring
  have hA0P0 : A0 * P0 = 0 := by simp only [P0, Matrix.mul_sub, Matrix.mul_one, hA03']; ext i j; simp
  have hP0A0 : P0 * A0 = 0 := by simp only [P0, Matrix.sub_mul, Matrix.one_mul, hA03]; ext i j; simp
  -- Polarize (A0 + r A1)^3 = (1 + r^2)(A0 + r A1)
  have hlin : ∀ r : ℝ, Ay_of A (y + r • z1) = A0 + r • A1 := by
    intro r; ext i j
    simp only [A0, A1, Ay_of, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ => by ring
  have hnorm : ∀ r : ℝ, ∑ s, (y + r • z1) s * (y + r • z1) s = 1 + r ^ 2 := by
    intro r
    have hex : ∑ s, (y s + r * z1 s) * (y s + r * z1 s) =
        (∑ s, y s * y s) + 2 * r * (∑ s, y s * z1 s) + r ^ 2 * ∑ s, z1 s * z1 s := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, hy, hyz1, hz1] using by ring
  have hpol : (A0 * A0 * A1 + A0 * A1 * A0 + A1 * (A0 * A0) = A1) ∧
      (A0 * (A1 * A1) + A1 * A0 * A1 + (A1 * A1) * A0 = A0) := by
    have hentry : ∀ i j : Fin 21,
        (A0 * A0 * A1 + A0 * A1 * A0 + A1 * (A0 * A0)) i j = A1 i j ∧
        (A0 * (A1 * A1) + A1 * A0 * A1 + (A1 * A1) * A0) i j = A0 i j := by
      intro i j
      have hpoly : ∀ r : ℝ,
          ((A0 * A0 * A0) i j - A0 i j) +
          ((A0 * A0 * A1 + A0 * A1 * A0 + A1 * (A0 * A0)) i j - A1 i j) * r +
          ((A0 * (A1 * A1) + A1 * A0 * A1 + (A1 * A1) * A0) i j - A0 i j) * r ^ 2 +
          ((A1 * A1 * A1) i j - A1 i j) * r ^ 3 = 0 := by
        intro r
        have h := congrFun (congrFun (hAy3 (y + r • z1)) i) j
        rw [hlin r, hnorm r] at h
        have hex : (A0 + r • A1) * (A0 + r • A1) * (A0 + r • A1) =
            (A0 * A0 * A0) +
            r • (A0 * A0 * A1 + A0 * A1 * A0 + A1 * (A0 * A0)) +
            (r ^ 2) • (A0 * (A1 * A1) + A1 * A0 * A1 + (A1 * A1) * A0) +
            (r ^ 3) • (A1 * A1 * A1) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc]
          ext a b; simp; ring
        rw [hex] at h
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢; linarith
      obtain ⟨_, c1, c2, _⟩ := poly3_zero hpoly
      exact ⟨by linarith, by linarith⟩
    exact ⟨by ext i j; exact (hentry i j).1, by ext i j; exact (hentry i j).2⟩
  -- Diagonal blocks of A1 vanish
  have hpp : Pp * A1 * Pp = 0 := by
    have h := congrArg (fun M => Pp * M * Pp) hpol.1
    have e1 : Pp * (A0 * A0 * A1) * Pp = Pp * A1 * Pp := by
      calc Pp * (A0 * A0 * A1) * Pp = ((Pp * A0) * A0) * A1 * Pp := by simp only [Matrix.mul_assoc]
        _ = Pp * A1 * Pp := by rw [hPpA0, hPpA0]
    have e2 : Pp * (A0 * A1 * A0) * Pp = Pp * A1 * Pp := by
      calc Pp * (A0 * A1 * A0) * Pp = (Pp * A0) * A1 * (A0 * Pp) := by simp only [Matrix.mul_assoc]
        _ = Pp * A1 * Pp := by rw [hPpA0, hA0Pp]
    have e3 : Pp * (A1 * (A0 * A0)) * Pp = Pp * A1 * Pp := by
      calc Pp * (A1 * (A0 * A0)) * Pp = Pp * A1 * (A0 * (A0 * Pp)) := by simp only [Matrix.mul_assoc]
        _ = Pp * A1 * Pp := by rw [hA0Pp, hA0Pp]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢; linarith
  have hmm : Pm * A1 * Pm = 0 := by
    have h := congrArg (fun M => Pm * M * Pm) hpol.1
    have e1 : Pm * (A0 * A0 * A1) * Pm = Pm * A1 * Pm := by
      calc Pm * (A0 * A0 * A1) * Pm = ((Pm * A0) * A0) * A1 * Pm := by simp only [Matrix.mul_assoc]
        _ = Pm * A1 * Pm := by rw [hPmA0, Matrix.neg_mul, hPmA0, neg_neg]
    have e2 : Pm * (A0 * A1 * A0) * Pm = Pm * A1 * Pm := by
      calc Pm * (A0 * A1 * A0) * Pm = (Pm * A0) * A1 * (A0 * Pm) := by simp only [Matrix.mul_assoc]
        _ = Pm * A1 * Pm := by rw [hPmA0, hA0Pm]; simp
    have e3 : Pm * (A1 * (A0 * A0)) * Pm = Pm * A1 * Pm := by
      calc Pm * (A1 * (A0 * A0)) * Pm = Pm * A1 * (A0 * (A0 * Pm)) := by simp only [Matrix.mul_assoc]
        _ = Pm * A1 * Pm := by rw [hA0Pm, Matrix.mul_neg, hA0Pm, neg_neg]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢; linarith
  have h00 : P0 * A1 * P0 = 0 := by
    have h := congrArg (fun M => P0 * M * P0) hpol.1
    have e1 : P0 * (A0 * A0 * A1) * P0 = 0 := by
      calc P0 * (A0 * A0 * A1) * P0 = (P0 * A0) * A0 * A1 * P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP0A0]; simp
    have e2 : P0 * (A0 * A1 * A0) * P0 = 0 := by
      calc P0 * (A0 * A1 * A0) * P0 = (P0 * A0) * A1 * A0 * P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP0A0]; simp
    have e3 : P0 * (A1 * (A0 * A0)) * P0 = 0 := by
      calc P0 * (A1 * (A0 * A0)) * P0 = P0 * A1 * A0 * (A0 * P0) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hA0P0]; simp
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3, add_zero, add_zero] at h
    exact h.symm
  -- From P0 * A1 * Pp = 0 and P0 * hpol.2 * P0, deduce P0 * A1 * Pm = 0
  have hC0' : P0 * A1 * Pp = 0 := hC0
  have hPpA1P0 : Pp * A1 * P0 = 0 := by
    have h := congrArg Matrix.transpose hC0'
    simp only [Matrix.transpose_mul, hP0T, hA1T, hPpT, Matrix.transpose_zero, Matrix.mul_assoc] at h
    simpa only [Matrix.mul_assoc] using h
  have hP0_eq : P0 * A1 * Pp * A1 * P0 = P0 * A1 * Pm * A1 * P0 := by
    have h := congrArg (fun M => P0 * M * P0) hpol.2
    have e1 : P0 * (A0 * (A1 * A1)) * P0 = 0 := by
      calc P0 * (A0 * (A1 * A1)) * P0 = (P0 * A0) * (A1 * A1) * P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP0A0]; simp
    have e3 : P0 * ((A1 * A1) * A0) * P0 = 0 := by
      calc P0 * ((A1 * A1) * A0) * P0 = P0 * (A1 * A1) * (A0 * P0) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hA0P0]; simp
    have erhs : P0 * A0 * P0 = 0 := by rw [hP0A0, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e3, erhs, zero_add, add_zero] at h
    have hsub : P0 * (A1 * A0 * A1) * P0 = P0 * (A1 * (Pp - Pm) * A1) * P0 :=
      congrArg (fun M => P0 * (A1 * M * A1) * P0) hA0_eq
    rw [hsub] at h
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] at h
    simp only [Matrix.mul_assoc]
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.sub_apply, Matrix.zero_apply] at hij ⊢; linarith
  have hPmA1P0 : Pm * A1 * P0 = 0 := by
    refine mat_eq_of_mulVec fun x => ?_
    rw [Matrix.zero_mulVec]
    refine eq_zero_of_sum_sq_zero ?_
    have h1 : ∑ i, (Pm * A1 * P0).mulVec x i * (Pm * A1 * P0).mulVec x i =
        ∑ i, x i * (P0 * A1 * Pm * A1 * P0).mulVec x i := by
      have hmv : (Pm * A1 * P0).mulVec x = Pm.mulVec (A1.mulVec (P0.mulVec x)) := by
        simp only [← Matrix.mulVec_mulVec]
      rw [hmv, dot_idemp_sq hPmT hPm_sq, dot_mulVec_symm hA1T, dot_mulVec_symm hP0T]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, ← hP0_eq]
    have hzero : P0 * A1 * Pp * A1 * P0 = 0 := by
      calc P0 * A1 * Pp * A1 * P0 = (P0 * A1 * Pp) * (A1 * P0) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hC0, Matrix.zero_mul]
    rw [hzero, Matrix.zero_mulVec]; simp
  have hP0A1Pm : P0 * A1 * Pm = 0 := by
    have h := congrArg Matrix.transpose hPmA1P0
    simp only [Matrix.transpose_mul, hP0T, hA1T, hPmT, Matrix.transpose_zero, Matrix.mul_assoc] at h
    simpa only [Matrix.mul_assoc] using h
  -- Hence A1 = Pp * A1 * Pm + Pm * A1 * Pp, and A1 * P0 = 0, P0 * A1 = 0
  have hA1P0 : A1 * P0 = 0 := by
    calc A1 * P0 = 1 * A1 * P0 := by rw [Matrix.one_mul]
      _ = (Pp + Pm + P0) * A1 * P0 := by rw [hPsum]
      _ = Pp * A1 * P0 + Pm * A1 * P0 + P0 * A1 * P0 := by simp only [Matrix.add_mul]
      _ = 0 := by rw [hPpA1P0, hPmA1P0, h00, add_zero, add_zero]
  have hP0A1 : P0 * A1 = 0 := by
    have h := congrArg Matrix.transpose hA1P0
    simp only [Matrix.transpose_mul, hP0T, hA1T, Matrix.transpose_zero] at h; exact h
  have hA1_dec : A1 = Pp * A1 * Pm + Pm * A1 * Pp := by
    calc A1 = 1 * A1 * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Pp + Pm + P0) * A1 * (Pp + Pm + P0) := by rw [hPsum]
      _ = Pp * A1 * Pp + Pp * A1 * Pm + Pp * A1 * P0 +
          (Pm * A1 * Pp + Pm * A1 * Pm + Pm * A1 * P0) +
          (P0 * A1 * Pp + P0 * A1 * Pm + P0 * A1 * P0) := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = Pp * A1 * Pm + Pm * A1 * Pp := by
            rw [hpp, hPpA1P0, hmm, hPmA1P0, hC0, hP0A1Pm, h00]
            simp only [add_zero, zero_add]
  have hanti : A0 * A1 + A1 * A0 = 0 := by
    have h1 : A0 * A1 = Pp * A1 * Pm - Pm * A1 * Pp := by
      conv_lhs => rw [hA1_dec]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hA0Pp, hA0Pm]
      simp only [Matrix.neg_mul]; abel
    have h2 : A1 * A0 = -(Pp * A1 * Pm) + Pm * A1 * Pp := by
      conv_lhs => rw [hA1_dec]
      rw [Matrix.add_mul, Matrix.mul_assoc (Pp * A1), Matrix.mul_assoc (Pm * A1), hPmA0, hPpA0]
      simp only [Matrix.mul_neg]
    rw [h1, h2]; abel
  -- Now prove A1 * A1 = A0 * A0 via hpol.2!
  have hsq : A1 * A1 = A0 * A0 := by
    have hPp_sq_eq : Pp * A1 * Pm * A1 * Pp = Pp := by
      have h := congrArg (fun M => Pp * M * Pp) hpol.2
      have e1 : Pp * (A0 * (A1 * A1)) * Pp = Pp * A1 * Pm * A1 * Pp := by
        calc Pp * (A0 * (A1 * A1)) * Pp = (Pp * A0) * A1 * 1 * A1 * Pp := by simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = Pp * A1 * (Pp + Pm + P0) * A1 * Pp := by rw [hPpA0, ← hPsum]
          _ = (Pp * A1 * Pp) * A1 * Pp + Pp * A1 * Pm * A1 * Pp + (Pp * A1 * P0) * A1 * Pp := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Pp * A1 * Pm * A1 * Pp := by rw [hpp, hPpA1P0]; simp
      have e3 : Pp * ((A1 * A1) * A0) * Pp = Pp * A1 * Pm * A1 * Pp := by
        calc Pp * ((A1 * A1) * A0) * Pp = Pp * A1 * 1 * A1 * (A0 * Pp) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = Pp * A1 * (Pp + Pm + P0) * A1 * Pp := by rw [hA0Pp, ← hPsum]
          _ = (Pp * A1 * Pp) * A1 * Pp + Pp * A1 * Pm * A1 * Pp + (Pp * A1 * P0) * A1 * Pp := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Pp * A1 * Pm * A1 * Pp := by rw [hpp, hPpA1P0]; simp
      have emid : Pp * (A1 * A0 * A1) * Pp = -(Pp * A1 * Pm * A1 * Pp) := by
        have hsub : Pp * (A1 * A0 * A1) * Pp = Pp * (A1 * (Pp - Pm) * A1) * Pp :=
          congrArg (fun M => Pp * (A1 * M * A1) * Pp) hA0_eq
        rw [hsub]
        calc Pp * (A1 * (Pp - Pm) * A1) * Pp = (Pp * A1 * Pp) * A1 * Pp - Pp * A1 * Pm * A1 * Pp := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          _ = -(Pp * A1 * Pm * A1 * Pp) := by rw [hpp]; simp
      have erhs : Pp * A0 * Pp = Pp := by rw [hPpA0, hPp_sq]
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, emid, e3, erhs] at h
      ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.neg_apply] at hij ⊢; linarith
    have hPm_sq_eq : Pm * A1 * Pp * A1 * Pm = Pm := by
      have h := congrArg (fun M => Pm * M * Pm) hpol.2
      have e1 : Pm * (A0 * (A1 * A1)) * Pm = -(Pm * A1 * Pp * A1 * Pm) := by
        calc Pm * (A0 * (A1 * A1)) * Pm = (Pm * A0) * A1 * 1 * A1 * Pm := by simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = -(Pm * A1 * (Pp + Pm + P0) * A1 * Pm) := by rw [hPmA0, ← hPsum]; simp only [Matrix.neg_mul]
          _ = -((Pm * A1 * Pp * A1 * Pm) + (Pm * A1 * Pm) * A1 * Pm + (Pm * A1 * P0) * A1 * Pm) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = -(Pm * A1 * Pp * A1 * Pm) := by rw [hmm, hPmA1P0]; simp
      have e3 : Pm * ((A1 * A1) * A0) * Pm = -(Pm * A1 * Pp * A1 * Pm) := by
        calc Pm * ((A1 * A1) * A0) * Pm = Pm * A1 * 1 * A1 * (A0 * Pm) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = -(Pm * A1 * (Pp + Pm + P0) * A1 * Pm) := by rw [hA0Pm, ← hPsum]; simp only [Matrix.mul_neg]
          _ = -((Pm * A1 * Pp * A1 * Pm) + (Pm * A1 * Pm) * A1 * Pm + (Pm * A1 * P0) * A1 * Pm) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = -(Pm * A1 * Pp * A1 * Pm) := by rw [hmm, hPmA1P0]; simp
      have emid : Pm * (A1 * A0 * A1) * Pm = Pm * A1 * Pp * A1 * Pm := by
        have hsub : Pm * (A1 * A0 * A1) * Pm = Pm * (A1 * (Pp - Pm) * A1) * Pm :=
          congrArg (fun M => Pm * (A1 * M * A1) * Pm) hA0_eq
        rw [hsub]
        calc Pm * (A1 * (Pp - Pm) * A1) * Pm = Pm * A1 * Pp * A1 * Pm - (Pm * A1 * Pm) * A1 * Pm := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          _ = Pm * A1 * Pp * A1 * Pm := by rw [hmm]; simp
      have erhs : Pm * A0 * Pm = -Pm := by rw [hPmA0, Matrix.neg_mul, hPm_sq]
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, emid, e3, erhs] at h
      ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.neg_apply] at hij ⊢; linarith
    have hPpm : Pp * Pm = 0 := by
      simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, hA04, hA03', hA03]
      ext i j; simp; ring
    have hPmp : Pm * Pp = 0 := by
      simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, hA04, hA03', hA03]
      ext i j; simp; ring
    calc A1 * A1 = (Pp * A1 * Pm + Pm * A1 * Pp) * (Pp * A1 * Pm + Pm * A1 * Pp) := by
          conv_lhs => rw [hA1_dec]
      _ = (Pp * A1 * (Pm * Pp) * A1 * Pm) + (Pp * A1 * (Pm * Pm) * A1 * Pp) +
          (Pm * A1 * (Pp * Pp) * A1 * Pm) + (Pm * A1 * (Pp * Pm) * A1 * Pp) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = Pp + Pm := by rw [hPmp, hPpm, hPm_sq, hPp_sq, hPp_sq_eq, hPm_sq_eq]; simp
      _ = A0 * A0 := hA02_eq.symm
  exact ⟨hanti, hsq⟩

end Helpers

theorem main : H1 → H2 →
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  dsimp only [OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1]
  intro A Q v hAT hQ1 hQ2 hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv
  obtain ⟨y, z1, xp, e, hy, hz1, hyz1, hxp1, hxpP, hCxp, he1, heP0, he_eq, hg_xpe, hzall⟩ :=
    h1 A Q v hAT (fun a i j k => ⟨hQ1 a i j k, hQ2 a i j k⟩) hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv
  have hC0 :=
    h2 A Q v y z1 xp e hAT (fun a i j k => ⟨hQ1 a i j k, hQ2 a i j k⟩) hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv
      hy hz1 hyz1 hxp1 hxpP hCxp he1 heP0 he_eq hg_xpe hzall
  obtain ⟨hanti, hsq⟩ := anticomm_and_sq_of_P0_M_Pp_zero A hAT hAy3 y z1 hy hz1 hyz1 hC0
  exact ⟨y, z1, hy, hz1, hyz1, hanti, hsq⟩

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

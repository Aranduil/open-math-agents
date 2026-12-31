import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-
Vanishing of the block P_+(y) M(z) P_-(y) for type (21, 10), reduced to one geometric case and one algebraic statement.
Let v(a,s) be the vectors with q_a = sum <v_as,x> p_s and A_s v_at + A_t v_as = 0, and V(y,z) = sum y_a z_s v_as.
* H1 (geometry): if V(y,y) is not zero, the ten shape operators have a common unit kernel vector.
* H2 (algebra): the triple relation M(y) M(z) M(y) = <y,z> M(y) - <Jy,z> M(Jy) for a common kernel vector and a complex
  structure J.
Proved here: if V(y,y) = 0, then e = V(y,z1) is a common unit kernel vector (M(z) e = - M(z1) V(y,z) = 0, and e is the
gradient of q_y at a unit vector x with M(z1) x = x, which has length one by the Ozeki-Takeuchi equation).
A common kernel vector e gives J a s = <v_as, e>. The triple relation gives z1 = +-Jy and M(y) M(z) M(y) = 0.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open scoped BigOperators Matrix

/-- For an anticommuting square-matching pair (y, z1) of the Ozeki-Takeuchi data of type (21, 10) with V(y,y) not zero,
the ten shape operators have a common unit kernel vector. -/
def H1 : Prop :=
 ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
  (v : Fin 10 → Fin 10 → Fin 21 → ℝ) (y z : Fin 10 → ℝ),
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
 dy y y = 1 → dy z z = 1 → dy y z = 0 → M y * M z + M z * M y = 0 → M z * M z = M y * M y →
 ∑ a, ∑ s, (y a * y s) • v a s ≠ 0 → ∃ e : Fin 21 → ℝ, dp e e = 1 ∧ ∀ s, A s *ᵥ e = 0

/-- Ten symmetric matrices of size 21 with a common kernel vector, M(y)^3 = |y|^2 M(y), trace M(y)^2 = 12 |y|^2,
and a complex structure J with M(Jy)^2 = M(y)^2 and M(y) M(Jy) = - M(Jy) M(y), satisfy the triple relation. -/
def H2 : Prop :=
 ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ) (e : Fin 21 → ℝ),
 let M (y : Fin 10 → ℝ) := ∑ s, y s • A s
 (∀ s, (A s).transpose = A s) → (∀ y, M y * M y * M y = (∑ s, y s * y s) • M y) →
 (∀ y, (M y * M y).trace = 12 * ∑ s, y s * y s) →
 ∑ i, e i * e i = 1 → (∀ s, A s *ᵥ e = 0) → J.transpose = -J → J * J = -1 →
 (∀ y, M y * M (y ᵥ* J) + M (y ᵥ* J) * M y = 0) → (∀ y, M (y ᵥ* J) * M (y ᵥ* J) = M y * M y) →
 ∀ y z, M y * M z * M y = (∑ s, y s * z s) • M y - (∑ s, (y ᵥ* J) s * z s) • M (y ᵥ* J)

section
variable {n : Type} [Fintype n] [DecidableEq n]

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

/-- the symmetric trilinear form of a cubic -/
theorem trilin (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (hQ : ∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j) :
    ∃ T : (Fin 10 → ℝ) → (Fin 21 → ℝ) → (Fin 21 → ℝ) → (Fin 21 → ℝ) → ℝ,
      (∀ y a b c d, T y (a + d) b c = T y a b c + T y d b c) ∧
      (∀ y a b c, T y a b c = T y b a c) ∧ (∀ y a b c, T y a b c = T y a c b) ∧
      (∀ y (x d : Fin 21 → ℝ), ∑ i, d i * (∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) = 3 * T y d x x) ∧
      (∀ y (x : Fin 21 → ℝ), ∑ a, y a * ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k = T y x x x) := by
  refine ⟨fun y a b c => ∑ s, y s * ∑ i, ∑ j, ∑ k, Q s i j k * a i * b j * c k, ?_, ?_, ?_, ?_, ?_⟩
  · intro y a b c d
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · intro y a b c
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(hQ s j i k).1]; ring
  · intro y a b c
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(hQ s i k j).2]; ring
  · intro y x d
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  · intro y x; rfl

theorem core (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (v : Fin 10 → Fin 10 → Fin 21 → ℝ) (e : Fin 21 → ℝ)
    (alg : H2)
    (hA : ∀ s, (A s).transpose = A s)
    (hQ : ∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j)
    (h3 : ∀ y : Fin 10 → ℝ, (∑ s, y s • A s) * (∑ s, y s • A s) * (∑ s, y s • A s) =
      (∑ s, y s * y s) • ∑ s, y s • A s)
    (htr : ∀ y : Fin 10 → ℝ, ((∑ s, y s • A s) * (∑ s, y s • A s)).trace = 12 * ∑ s, y s * y s)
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
    (hq : ∀ a (x : Fin 21 → ℝ), ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k =
      ∑ s, (∑ i, v a s i * x i) * ∑ i, ∑ j, A s i j * x i * x j)
    (he : ∑ i, e i * e i = 1) (hAe : ∀ s, A s *ᵥ e = 0) :
    ∃ J : Matrix (Fin 10) (Fin 10) ℝ, ∀ y z : Fin 10 → ℝ,
      (∑ s, y s • A s) * (∑ s, z s • A s) * (∑ s, y s • A s) =
      (∑ s, y s * z s) • (∑ s, y s • A s) - (∑ s, (y ᵥ* J) s * z s) • (∑ s, (y ᵥ* J) s • A s) := by
  obtain ⟨T, Tadd, T12, T23, Tg, Tq⟩ := trilin Q hQ
  obtain ⟨M, hM⟩ : ∃ M : (Fin 10 → ℝ) → Matrix (Fin 21) (Fin 21) ℝ, ∀ y, M y = ∑ s, y s • A s :=
    ⟨_, fun _ => rfl⟩
  let J : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun a s => v a s ⬝ᵥ e
  have hMs : ∀ y, (M y).transpose = M y := by
    intro y; rw [hM, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, hA]
  have hMe : ∀ y, M y *ᵥ e = 0 := by
    intro y; rw [hM, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun s _ => by rw [Matrix.smul_mulVec, hAe, smul_zero]
  have hadd : ∀ y z, M (y + z) = M y + M z := by
    intro y z; simp only [hM, Pi.add_apply, add_smul, Finset.sum_add_distrib]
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
  simp only [← hM] at h3 htr g1 g2 g4
  simp only [Tg, Tq] at g1 g2
  have he' : e ⬝ᵥ e = 1 := he
  have cube : ∀ y, M y * M y * M y = (y ⬝ᵥ y) • M y := h3
  have eM : ∀ y x, e ⬝ᵥ (M y *ᵥ x) = 0 := by
    intro y x; rw [← mv_sym (hMs y), hMe, zero_dotProduct]
  have Me : ∀ y x, M y *ᵥ (x + e) = M y *ᵥ x := fun y x => by rw [Matrix.mulVec_add, hMe, add_zero]
  have Ae : ∀ s x, A s *ᵥ (x + e) = A s *ᵥ x := fun s x => by rw [Matrix.mulVec_add, hAe, add_zero]
  have pe : ∀ s x, (x + e) ⬝ᵥ A s *ᵥ (x + e) = x ⬝ᵥ A s *ᵥ x := by
    intro s x
    rw [Ae, add_dotProduct, ← mv_sym (hA s) e x, hAe, zero_dotProduct, add_zero]
  have eA : ∀ s x, e ⬝ᵥ (A s *ᵥ x) = 0 := by
    intro s x; rw [← mv_sym (hA s), hAe, zero_dotProduct]
  -- the cubic along e
  have Txx : ∀ y x, T y x x x = ∑ a, y a * ∑ s, (v a s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x) := by
    intro y x; rw [← Tq]; exact Finset.sum_congr rfl fun a _ => by rw [hq]; rfl
  have Te1 : ∀ y x, T y (x + e) (x + e) (x + e) = T y x x x + x ⬝ᵥ M (y ᵥ* J) *ᵥ x := by
    intro y x
    have k2 : ∀ s, (y ᵥ* J) s = ∑ a, y a * (v a s ⬝ᵥ e) := fun s => rfl
    rw [Txx, Txx, ← pM]
    simp only [pe, dotProduct_add, add_mul, mul_add, Finset.sum_add_distrib, k2, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  have Tadd2 : ∀ y a b c d, T y a (b + d) c = T y a b c + T y a d c := by
    intro y a b c d; rw [T12, Tadd, T12 y b, T12 y d]
  have Tadd3 : ∀ y a b c d, T y a b (c + d) = T y a b c + T y a b d := by
    intro y a b c d; rw [T23, Tadd2, T23 y a c, T23 y a d]
  have Tz : ∀ y b c, T y 0 b c = 0 := by intro y b c; have := Tadd y 0 b c 0; simp at this; exact this
  have Tneg : ∀ y a b c, T y (-a) b c = -T y a b c := by
    intro y a b c
    have := Tadd y a b c (-a)
    rw [add_neg_cancel, Tz] at this; linarith
  -- T(e,x,x) = h/3
  have Tn3 : ∀ y x, T y (-x) (-x) (-x) = -T y x x x := by
    intro y x; rw [Tneg, T12, Tneg, T23, T12, Tneg]
    ring
  have Kq : ∀ y (x : Fin 21 → ℝ), (-x) ⬝ᵥ M y *ᵥ (-x) = x ⬝ᵥ M y *ᵥ x := by
    intro y x; rw [Matrix.mulVec_neg, neg_dotProduct_neg]
  have Tee : ∀ y x, 3 * T y e x x = x ⬝ᵥ M (y ᵥ* J) *ᵥ x ∧ T y e e x = 0 := by
    intro y x
    have s0 := Te1 y 0
    have s1 := Te1 y x
    have s2 := Te1 y (-x)
    have s3 := Te1 y (x + e)
    rw [Me, add_dotProduct, eM, add_zero] at s3
    rw [Kq, Tn3] at s2
    have t1 := T12 y x e x
    have t2 := T23 y x x e
    have t3 := T23 y e x e
    have t4 := T12 y x e e
    have n1 : T y (-x) (-x) e = T y x x e := by rw [Tneg, T12, Tneg, T12]; ring
    have n2 : T y (-x) e e = - T y x e e := Tneg _ _ _ _
    have t5 := T12 y (-x) e (-x)
    have t6 := T23 y (-x) (-x) e
    have t7 := T23 y e (-x) e
    have t8 := T12 y (-x) e e
    simp only [zero_add, Tz, Matrix.mulVec_zero, dotProduct_zero] at s0
    simp only [Tadd, Tadd2, Tadd3] at s1 s2 s3
    constructor <;> linarith
  have Ted : ∀ y x d, 6 * T y d x e = 2 * (d ⬝ᵥ M (y ᵥ* J) *ᵥ x) := by
    intro y x d
    have a1 := (Tee y (x + d)).1
    have a2 := (Tee y x).1
    have a3 := (Tee y d).1
    have a4 : x ⬝ᵥ M (y ᵥ* J) *ᵥ d = d ⬝ᵥ M (y ᵥ* J) *ᵥ x := by rw [← mv_sym (hMs _), dotProduct_comm]
    simp only [Tadd2, Tadd3, Matrix.mulVec_add, dotProduct_add, add_dotProduct, a4] at a1
    have b1 := T23 y e x d
    have b2 : T y d x e = T y e d x := by rw [T23, T12]
    linarith
  -- gradient at x + e
  have Tge : ∀ y x d, 3 * T y d (x + e) (x + e) = 3 * T y d x x + 2 * (d ⬝ᵥ M (y ᵥ* J) *ᵥ x) := by
    intro y x d
    have a1 := Ted y x d
    have a2 := (Tee y d).2
    have a3 : T y d e x = T y d x e := T23 _ _ _ _
    have a4 : T y d e e = T y e e d := by rw [T12, T23]
    simp only [Tadd2, Tadd3]
    linarith
  have F1 : ∀ y, M y * M (y ᵥ* J) + M (y ᵥ* J) * M y = 0 := by
    intro y
    refine sym_zero _ ?_ fun x => ?_
    · rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hMs, hMs, add_comm]
    · have h := g1 y (x + e)
      have h' := g1 y x
      rw [Me, Tge] at h
      have k : (M y *ᵥ x) ⬝ᵥ (M (y ᵥ* J) *ᵥ x) = 0 := by linarith
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← mv_sym (hMs y), k, ← mv_sym (hMs (y ᵥ* J)), dotProduct_comm, k, add_zero]
  -- gradient as a vector
  obtain ⟨g, hg⟩ : ∃ g : (Fin 10 → ℝ) → (Fin 21 → ℝ) → (Fin 21 → ℝ), ∀ y x i,
      g y x i = ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k) := ⟨_, fun _ _ _ => rfl⟩
  simp only [← hg] at Tg g4
  have gT : ∀ y x d, d ⬝ᵥ g y x = 3 * T y d x x := fun y x d => Tg y x d
  have ge : ∀ y x, g y (x + e) = g y x + (2:ℝ) • (M (y ᵥ* J) *ᵥ x) := by
    intro y x; ext i
    have a1 := gT y (x + e) (Pi.single i 1)
    have a2 := gT y x (Pi.single i 1)
    rw [Tge, ← a2] at a1
    simpa using a1
  have sq : ∀ w : Fin 21 → ℝ, ∑ i, w i ^ 2 = w ⬝ᵥ w := fun w => Finset.sum_congr rfl fun i _ => by ring
  have dd : ∀ a b : Fin 21 → ℝ, ∑ i, a i * b i = a ⬝ᵥ b := fun _ _ => rfl
  simp only [sq, dd] at g4
  have F3 : ∀ y, M (y ᵥ* J) * M (y ᵥ* J) = M y * M y := by
    intro y
    rw [← sub_eq_zero]
    refine sym_zero _ ?_ fun x => ?_
    · simp only [Matrix.transpose_sub, Matrix.transpose_mul, hMs]
    · have w0 := g4 y x
      have w1 := g4 y (x + e)
      have w2 := g4 y (x + e + e)
      simp only [pe, Ae, Me, ← Matrix.mulVec_mulVec, ge] at w0 w1 w2
      have c1 : x ⬝ᵥ e = e ⬝ᵥ x := dotProduct_comm _ _
      have c2 : (M (y ᵥ* J) *ᵥ x) ⬝ᵥ g y x = g y x ⬝ᵥ (M (y ᵥ* J) *ᵥ x) := dotProduct_comm _ _
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, he', c1, c2, eA, add_zero] at w1 w2
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← mv_sym (hMs _),
        ← mv_sym (hMs y)]
      linarith
  -- J is an orthogonal complex structure
  have trp : ∀ y z, (M y * M z).trace = 12 * (y ⬝ᵥ z) := by
    intro y z
    have h1 : (M (y + z) * M (y + z)).trace = 12 * ((y + z) ⬝ᵥ (y + z)) := htr (y + z)
    have h2 : (M y * M y).trace = 12 * (y ⬝ᵥ y) := htr y
    have h3 : (M z * M z).trace = 12 * (z ⬝ᵥ z) := htr z
    rw [hadd] at h1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, h2, h3, dotProduct_add, add_dotProduct] at h1
    rw [Matrix.trace_mul_comm (M z), dotProduct_comm z y] at h1
    linarith
  have j1 : ∀ y : Fin 10 → ℝ, y ⬝ᵥ (y ᵥ* J) = 0 := by
    intro y
    have := congrArg Matrix.trace (F1 y)
    rw [Matrix.trace_add, Matrix.trace_mul_comm (M (y ᵥ* J)), trp, Matrix.trace_zero] at this
    linarith
  have j2 : ∀ y : Fin 10 → ℝ, (y ᵥ* J) ⬝ᵥ (y ᵥ* J) = y ⬝ᵥ y := by
    intro y
    have := congrArg Matrix.trace (F3 y)
    rw [trp, trp] at this; linarith
  have hJt : J.transpose = -J := by
    have : J + J.transpose = 0 := by
      refine sym_zero _ ?_ fun x => ?_
      · rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      · have a1 := j1 x
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_transpose, a1, Matrix.dotProduct_mulVec, dotProduct_comm,
          a1, add_zero]
    exact eq_neg_of_add_eq_zero_right this
  have hJJ : J * J = -1 := by
    have : J * J + 1 = 0 := by
      refine sym_zero _ ?_ fun x => ?_
      · rw [Matrix.transpose_add, Matrix.transpose_mul, hJt, neg_mul_neg, Matrix.transpose_one]
      · have a1 := j2 x
        have a2 : x ᵥ* J = -(J *ᵥ x) := by rw [← Matrix.mulVec_transpose, hJt, Matrix.neg_mulVec]
        nth_rw 2 [a2] at a1
        rw [dotProduct_neg, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at a1
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]; linarith
    exact eq_neg_of_add_eq_zero_left this
  have R : ∀ y z, M y * M z * M y = (y ⬝ᵥ z) • M y - ((y ᵥ* J) ⬝ᵥ z) • M (y ᵥ* J) := by
    have := alg A J e hA (by simpa only [← hM] using h3) (by simpa only [← hM] using htr) he hAe hJt hJJ
      (by simpa only [← hM] using F1) (by simpa only [← hM] using F3)
    simp only [← hM] at this
    exact this
  exact ⟨J, by simp only [← hM]; exact R⟩

/-- if `V(y,y) = 0`, then `e = V(y,z1)` is a common unit kernel vector -/
theorem kernel (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (v : Fin 10 → Fin 10 → Fin 21 → ℝ) (y z1 : Fin 10 → ℝ)
    (M : (Fin 10 → ℝ) → Matrix (Fin 21) (Fin 21) ℝ) (hM : ∀ y, M y = ∑ s, y s • A s)
    (hA : ∀ s, (A s).transpose = A s)
    (hQ : ∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j)
    (cube : ∀ y, M y * M y * M y = (y ⬝ᵥ y) • M y)
    (htr0 : ∀ s, (A s).trace = 0) (htr : ∀ y, (M y * M y).trace = 12 * (y ⬝ᵥ y))
    (g4 : ∀ x : Fin 21 → ℝ, (∑ s, y s * (x ⬝ᵥ A s *ᵥ x)) ^ 2 +
      (∑ i, (∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) ^ 2) +
      3 * (y ⬝ᵥ y) * (∑ s, (x ⬝ᵥ A s *ᵥ x) ^ 2) -
      4 * (∑ s, (x ⬝ᵥ A s *ᵥ x) * ((A s *ᵥ x) ⬝ᵥ ((M y * M y) *ᵥ x))) -
      4 * (x ⬝ᵥ x) * (∑ i, (M y *ᵥ x) i ^ 2) + 4 * (∑ s, ((A s *ᵥ x) ⬝ᵥ (M y *ᵥ x)) ^ 2) = 0)
    (hq : ∀ a (x : Fin 21 → ℝ), ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k = ∑ s, (v a s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x))
    (hv : ∀ a s t, A s *ᵥ v a t + A t *ᵥ v a s = 0)
    (hy : y ⬝ᵥ y = 1) (hz : z1 ⬝ᵥ z1 = 1) (hyz : y ⬝ᵥ z1 = 0)
    (hanti : M y * M z1 + M z1 * M y = 0) (hsq : M z1 * M z1 = M y * M y)
    (h0 : ∑ a, ∑ s, (y a * y s) • v a s = 0) :
    ∃ e : Fin 21 → ℝ, e ⬝ᵥ e = 1 ∧ ∀ s, A s *ᵥ e = 0 := by
  obtain ⟨T, Tadd, T12, T23, Tg, Tq⟩ := trilin Q hQ
  have hMs : ∀ y, (M y).transpose = M y := by
    intro y; rw [hM, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, hA]
  have hadd : ∀ y z, M (y + z) = M y + M z := by
    intro y z; simp only [hM, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hsm : ∀ (c : ℝ) y, M (c • y) = c • M y := by
    intro c y; simp only [hM, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have single : ∀ s, M (Pi.single s 1) = A s := by
    intro s; rw [hM, Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
  -- the vectors w s = V(y, s)
  obtain ⟨w, hw⟩ : ∃ w : Fin 10 → Fin 21 → ℝ, ∀ s, w s = ∑ a, y a • v a s := ⟨_, fun _ => rfl⟩
  have hwA : ∀ s t, A s *ᵥ w t + A t *ᵥ w s = 0 := by
    intro s t
    simp only [hw, Matrix.mulVec_sum, Matrix.mulVec_smul, ← Finset.sum_add_distrib, ← smul_add, hv, smul_zero,
      Finset.sum_const_zero]
  obtain ⟨V, hV⟩ : ∃ V : (Fin 10 → ℝ) → Fin 21 → ℝ, ∀ z, V z = ∑ s, z s • w s := ⟨_, fun _ => rfl⟩
  have hVs : ∀ s, V (Pi.single s 1) = w s := by
    intro s; rw [hV, Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
  have hMV : ∀ a b, M a *ᵥ V b + M b *ᵥ V a = 0 := by
    intro a b
    have k : ∀ a b, M a *ᵥ V b = ∑ s, ∑ t, (a s * b t) • (A s *ᵥ w t) := by
      intro a b
      rw [hM, hV, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.smul_mulVec, Matrix.mulVec_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [Matrix.mulVec_smul, smul_smul]
    rw [k a b, k b a, Finset.sum_comm (f := fun s t => (b s * a t) • (A s *ᵥ w t)), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [mul_comm (b t), ← smul_add, hwA, smul_zero]
  have hVy : V y = 0 := by
    rw [← h0, hV, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hw, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]
  have kA : ∀ z, M y *ᵥ V z = 0 := by
    intro z; have := hMV y z
    rwa [hVy, Matrix.mulVec_zero, add_zero] at this
  have kB : ∀ z, M z1 *ᵥ V z = 0 := by
    intro z
    have : (M z1 *ᵥ V z) ⬝ᵥ (M z1 *ᵥ V z) = 0 := by
      rw [mv_sym (hMs _), Matrix.mulVec_mulVec, hsq, ← Matrix.mulVec_mulVec, kA]; simp
    exact dotProduct_self_eq_zero.1 this
  have ke : ∀ z, M z *ᵥ V z1 = 0 := by
    intro z; have := hMV z z1
    rwa [kB, add_zero] at this
  refine ⟨V z1, ?_, fun s => by rw [← single]; exact ke _⟩
  -- a unit vector x with M(z1) x = x
  have c1 : M z1 * M z1 * M z1 = M z1 := by rw [cube, hz, one_smul]
  obtain ⟨x, hxx, hBx⟩ : ∃ x : Fin 21 → ℝ, x ⬝ᵥ x = 1 ∧ M z1 *ᵥ x = x := by
    have hP : M z1 * M z1 + M z1 ≠ 0 := by
      intro h
      have h1 := congrArg Matrix.trace h
      have h2 : (M z1).trace = 0 := by
        rw [hM, Matrix.trace_sum]; exact Finset.sum_eq_zero fun s _ => by rw [Matrix.trace_smul, htr0, smul_zero]
      rw [Matrix.trace_add, htr, h2, hz, Matrix.trace_zero] at h1
      norm_num at h1
    obtain ⟨u, hu⟩ : ∃ u, (M z1 * M z1 + M z1) *ᵥ u ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hP
      ext i j
      have := congrFun (hc (Pi.single j 1)) i
      simpa using this
    obtain ⟨w', hw'⟩ : ∃ w', w' = (M z1 * M z1 + M z1) *ᵥ u := ⟨_, rfl⟩
    rw [← hw'] at hu
    have hB : M z1 *ᵥ w' = w' := by
      rw [hw', Matrix.mulVec_mulVec, Matrix.mul_add, ← Matrix.mul_assoc, c1, add_comm]
    have hpos : 0 < w' ⬝ᵥ w' := by
      have h1 : 0 ≤ w' ⬝ᵥ w' := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact lt_of_le_of_ne h1 fun h => hu (dotProduct_self_eq_zero.1 h.symm)
    refine ⟨(Real.sqrt (w' ⬝ᵥ w'))⁻¹ • w', ?_, by rw [Matrix.mulVec_smul, hB]⟩
    have h2 := Real.mul_self_sqrt hpos.le
    have h3 := (Real.sqrt_pos.2 hpos).ne'
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    nth_rw 3 [← h2]
    field_simp
  -- polarized cubic relation
  have pol2 : ∀ a b, M a * M a * M b + M a * M b * M a + M b * M a * M a = (a ⬝ᵥ a) • M b + (2 * (a ⬝ᵥ b)) • M a := by
    intro y z
    have a := cube (y + z)
    have b := cube (y + (-1:ℝ) • z)
    have c := cube z
    have c4 : z ⬝ᵥ y = y ⬝ᵥ z := dotProduct_comm _ _
    rw [hadd] at a
    rw [hadd, hsm] at b
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, c4, smul_eq_mul] at a b
    have d : (2:ℝ) • (M y * M y * M z + M y * M z * M y + M z * M y * M y) = (M y + M z) * (M y + M z) * (M y + M z) -
        (M y + (-1:ℝ) • M z) * (M y + (-1:ℝ) • M z) * (M y + (-1:ℝ) • M z) - (2:ℝ) • (M z * M z * M z) := by
      simp only [neg_smul, one_smul, two_smul]; noncomm_ring
    rw [a, b, c] at d
    have d2 : M y * M y * M z + M y * M z * M y + M z * M y * M y =
        (1/2:ℝ) • ((2:ℝ) • (M y * M y * M z + M y * M z * M y + M z * M y * M y)) := by
      rw [smul_smul]; norm_num
    rw [d2, d]; module
  have qB : ∀ X : Fin 21 → ℝ, x ⬝ᵥ (M z1 *ᵥ X) = x ⬝ᵥ X := by
    intro X; rw [← mv_sym (hMs z1), hBx]
  have p1 : ∀ z, x ⬝ᵥ M z *ᵥ x = z1 ⬝ᵥ z := by
    intro z
    have h := congrArg (fun X => x ⬝ᵥ X *ᵥ x) (pol2 z1 z)
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, hBx, qB, hz, hxx] at h
    linarith
  -- polarize in the pair (z1, y)
  have p2 : ∀ z, (M z *ᵥ x) ⬝ᵥ (M y *ᵥ x) = y ⬝ᵥ z := by
    intro z
    have e1 := congrArg (fun X => x ⬝ᵥ X *ᵥ x) (pol2 (z1 + y) z)
    have e2 := congrArg (fun X => x ⬝ᵥ X *ᵥ x) (pol2 z1 z)
    have e3 := congrArg (fun X => x ⬝ᵥ X *ᵥ x) (pol2 y z)
    have f1 : ∀ X, M y *ᵥ (M z1 *ᵥ X) = -(M z1 *ᵥ (M y *ᵥ X)) := by
      intro X
      have := congrArg (fun K => K *ᵥ X) hanti
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec] at this
      exact eq_neg_of_add_eq_zero_left this
    have f2 : M z1 *ᵥ (M y *ᵥ x) = -(M y *ᵥ x) := by
      have := f1 x; rw [hBx] at this; exact neg_eq_iff_eq_neg.1 this.symm
    have f3 : ∀ X, x ⬝ᵥ (M y *ᵥ (M z1 *ᵥ X)) = -(x ⬝ᵥ (M y *ᵥ X)) := by
      intro X; rw [f1, dotProduct_neg, qB]
    have hy1 : y ⬝ᵥ z1 = 0 := hyz
    have hy2 : z1 ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact hyz
    have p3 : x ⬝ᵥ (M y *ᵥ x) = 0 := by rw [p1, hy2]
    rw [hadd] at e1
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mulVec, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_eq_mul, Matrix.mulVec_neg, dotProduct_neg, smul_add,
      ← Matrix.mulVec_mulVec, hBx, qB, f2, f3, hz, hy, hy1, hy2, hxx, p3] at e1 e2 e3
    have s1 : x ⬝ᵥ (M y *ᵥ (M z *ᵥ x)) = (M z *ᵥ x) ⬝ᵥ (M y *ᵥ x) := by
      rw [← mv_sym (hMs y), dotProduct_comm]
    have s2 : x ⬝ᵥ (M z *ᵥ (M y *ᵥ x)) = (M z *ᵥ x) ⬝ᵥ (M y *ᵥ x) := by rw [← mv_sym (hMs z)]
    rw [s1, s2] at e1
    linarith
  have p1s : ∀ s, x ⬝ᵥ A s *ᵥ x = z1 s := by intro s; rw [← single, p1]; simp
  have p2s : ∀ s, (A s *ᵥ x) ⬝ᵥ (M y *ᵥ x) = y s := by intro s; rw [← single s, p2]; simp
  have hA2x : M y *ᵥ (M y *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, ← hsq, ← Matrix.mulVec_mulVec, hBx, hBx]
  have wx : ∀ s, w s ⬝ᵥ x = 0 := by
    intro s
    rw [← hA2x, ← mv_sym (hMs y), ← hVs, kA, zero_dotProduct]
  -- gradient of q_y at x is V(y, z1)
  have cub : ∀ x, T y x x x = ∑ s, (w s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x) := by
    intro x
    rw [← Tq]
    simp only [hq, hw, Finset.mul_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  have grad : ∀ d, 3 * T y d x x = d ⬝ᵥ V z1 := by
    intro d
    have Tadd2 : ∀ y a b c d, T y a (b + d) c = T y a b c + T y a d c := by
      intro y a b c d; rw [T12, Tadd, T12 y b, T12 y d]
    have Tadd3 : ∀ y a b c d, T y a b (c + d) = T y a b c + T y a b d := by
      intro y a b c d; rw [T23, Tadd2, T23 y a c, T23 y a d]
    have c1 := cub (x + d)
    have c2 := cub (x + d + d)
    have c3 := cub x
    have c4 := cub d
    have r1 : d ⬝ᵥ V z1 = ∑ s, (w s ⬝ᵥ d) * z1 s := by
      rw [hV, dotProduct_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm d, mul_comm]
    have sy : ∀ s, d ⬝ᵥ A s *ᵥ x = x ⬝ᵥ A s *ᵥ d := by intro s; rw [← mv_sym (hA s), dotProduct_comm]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, wx, zero_add, sy, p1s] at c1 c2 c4
    rw [r1]
    have t1 : T y x d x = T y d x x := T12 _ _ _ _
    have t2 : T y x x d = T y d x x := by rw [T23, T12]
    have t3 : T y d x d = T y x d d := T12 _ _ _ _
    have t4 : T y d d x = T y x d d := by rw [T23, T12]
    have t0 : T y x x x = 0 := by rw [c3]; exact Finset.sum_eq_zero fun s _ => by rw [wx, zero_mul]
    simp only [Tadd, Tadd2, Tadd3, t0, t1, t2, t3, t4] at c1 c2
    have u1 : ∑ s, (w s ⬝ᵥ d) * (z1 s + x ⬝ᵥ A s *ᵥ d + (x ⬝ᵥ A s *ᵥ d + d ⬝ᵥ A s *ᵥ d)) =
        ∑ s, (w s ⬝ᵥ d) * z1 s + 2 * ∑ s, (w s ⬝ᵥ d) * (x ⬝ᵥ A s *ᵥ d) + ∑ s, (w s ⬝ᵥ d) * (d ⬝ᵥ A s *ᵥ d) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have u2 : ∀ F : Fin 10 → ℝ, (∀ s, F s = (w s ⬝ᵥ d + w s ⬝ᵥ d) * (z1 s + 4 * (x ⬝ᵥ A s *ᵥ d) + 4 * (d ⬝ᵥ A s *ᵥ d))) →
        ∑ s, F s = 2 * ∑ s, (w s ⬝ᵥ d) * z1 s + 8 * ∑ s, (w s ⬝ᵥ d) * (x ⬝ᵥ A s *ᵥ d) +
          8 * ∑ s, (w s ⬝ᵥ d) * (d ⬝ᵥ A s *ᵥ d) := by
      intro F hF
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [hF]; ring
    have c1' : ∑ s, (w s ⬝ᵥ d) * (z1 s + x ⬝ᵥ A s *ᵥ d + (x ⬝ᵥ A s *ᵥ d + d ⬝ᵥ A s *ᵥ d)) =
        3 * T y d x x + 3 * T y x d d + T y d d d := by
      refine Eq.trans (Finset.sum_congr rfl fun s _ => by ring) (c1.symm.trans (by ring))
    have c2' := c2.symm.trans (by ring :
      _ = 2 * (3 * T y d x x) + 4 * (3 * T y x d d) + 8 * T y d d d)
    rw [u2 _ (fun s => by ring)] at c2'
    rw [u1] at c1'
    linarith
  obtain ⟨g, hg⟩ : ∃ g : Fin 21 → ℝ, ∀ i,
      g i = ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k) := ⟨_, fun _ => rfl⟩
  have ge : g = V z1 := by
    ext i
    have a1 := Tg y x (Pi.single i 1)
    simp only [← hg] at a1
    rw [grad] at a1
    have a2 : (Pi.single i 1 : Fin 21 → ℝ) ⬝ᵥ g = (Pi.single i 1 : Fin 21 → ℝ) ⬝ᵥ V z1 := a1
    simpa using a2
  have sq : ∀ w : Fin 21 → ℝ, ∑ i, w i ^ 2 = w ⬝ᵥ w := fun w => Finset.sum_congr rfl fun i _ => by ring
  have h := g4 x
  simp only [← hg] at h
  have n1 : ∀ s, (A s *ᵥ x) ⬝ᵥ ((M y * M y) *ᵥ x) = z1 s := by
    intro s; rw [← Matrix.mulVec_mulVec, hA2x, dotProduct_comm, p1s]
  have n2 : (M y *ᵥ x) ⬝ᵥ (M y *ᵥ x) = 1 := by rw [mv_sym (hMs y), hA2x, hxx]
  have n3 : ∑ s, z1 s ^ 2 = 1 := by rw [← hz]; exact Finset.sum_congr rfl fun i _ => by ring
  have n4 : ∑ s, y s ^ 2 = 1 := by rw [← hy]; exact Finset.sum_congr rfl fun i _ => by ring
  have n5 : ∑ s, z1 s * z1 s = 1 := hz
  have n6 : ∑ s, y s * z1 s = 0 := hyz
  simp only [sq, ge, p1s, p2s, n1, n2, n3, n4, n5, n6, hy, hxx] at h
  linarith

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 A Q v y z1 p q g M Ax ny nx a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 b1 b2 b3 b4 b5 z b6 b7
  have hQ : ∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j := fun a i j k => ⟨a2 a i j k, a3 a i j k⟩
  have pp : ∀ s (x : Fin 21 → ℝ), ∑ i, ∑ j, A s i j * x i * x j = x ⬝ᵥ A s *ᵥ x := by
    intro s x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨e, he, hAe⟩ : ∃ e : Fin 21 → ℝ, ∑ i, e i * e i = 1 ∧ ∀ s, A s *ᵥ e = 0 := by
    by_cases h0 : ∑ a, ∑ s, (y a * y s) • v a s = 0
    · refine kernel A Q v y z1 M (fun _ => rfl) a1 hQ a4 a5 a6 (fun x => ?_) (fun a x => ?_) a13 b1 b2 b3 b4 b5 h0
      · have := a9 y x
        simp only [p, pp] at this
        exact this
      · have := a12 a x
        simp only [p, q, pp] at this
        exact this
    · exact h1 A Q v y z1 a1 hQ a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 b1 b2 b3 b4 b5 h0
  obtain ⟨J, R⟩ := core A Q v e h2 a1 hQ a4 a6 a7 a8 a9 a12 he hAe
  have R1 : M y * M z1 * M y = (∑ s, y s * z1 s) • M y - (∑ s, (y ᵥ* J) s * z1 s) • M (y ᵥ* J) := R y z1
  have R2 : M y * M z * M y = (∑ s, y s * z s) • M y - (∑ s, (y ᵥ* J) s * z s) • M (y ᵥ* J) := R y z
  rw [b3, zero_smul, zero_sub] at R1
  rw [b6, zero_smul, zero_sub] at R2
  have hadd : ∀ y z, M (y + z) = M y + M z := by
    intro y z; simp only [M, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have trp : ∀ y z : Fin 10 → ℝ, (M y * M z).trace = 12 * (y ⬝ᵥ z) := by
    intro y z
    have h1 : (M (y + z) * M (y + z)).trace = 12 * ((y + z) ⬝ᵥ (y + z)) := a6 (y + z)
    have h2 : (M y * M y).trace = 12 * (y ⬝ᵥ y) := a6 y
    have h3 : (M z * M z).trace = 12 * (z ⬝ᵥ z) := a6 z
    rw [hadd] at h1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, h2, h3, dotProduct_add, add_dotProduct] at h1
    rw [Matrix.trace_mul_comm (M z), dotProduct_comm z y] at h1
    linarith
  have c1 : M z1 * M z1 * M z1 = M z1 := by
    have h : M z1 * M z1 * M z1 = (∑ s, z1 s * z1 s) • M z1 := a4 z1
    rw [h, b2, one_smul]
  have B1 : M z1 = (∑ s, (y ᵥ* J) s * z1 s) • M (y ᵥ* J) := by
    have h : M y * M z1 * M y = -M z1 := by
      rw [eq_neg_of_add_eq_zero_left b4, neg_mul, mul_assoc, ← b5, ← mul_assoc, c1]
    rw [h] at R1
    exact neg_injective R1
  have n1 : z1 ⬝ᵥ z = 0 := b7
  have n2 : z1 ⬝ᵥ z1 = 1 := b2
  have t1 := trp z1 z1
  have t2 := trp z1 z
  rw [B1, Matrix.smul_mul, Matrix.trace_smul, n1, trp, smul_eq_mul] at t2
  have mu : (∑ s, (y ᵥ* J) s * z1 s) ≠ 0 := by
    intro h; rw [B1, h, n2] at t1; simp at t1
  have t3 : ∑ s, (y ᵥ* J) s * z s = 0 := by
    have : (y ᵥ* J) ⬝ᵥ z = 0 := by
      rcases mul_eq_zero.1 (t2.trans (mul_zero _)) with h | h
      · exact absurd h mu
      · linarith
    exact this
  rw [t3, zero_smul, neg_zero] at R2
  have e1 : (M y * M y + M y) * M z * (M y * M y - M y) = M y * (M y * M z * M y) * M y - M y * (M y * M z * M y) +
      (M y * M z * M y) * M y - M y * M z * M y := by noncomm_ring
  change (M y * M y + M y) * M z * (M y * M y - M y) = 0
  rw [e1, R2]; simp

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1
import Mathlib

/-
The conclusion of the parent leaf is reduced to the existence of a common kernel vector.
* H1 (geometry): the ten shape operators A_s have a common unit kernel vector e.
* H2 (algebra): symmetric A_s with common kernel vector and M(Jy)^2 = M(y)^2, M(y) M(Jy) + M(Jy) M(y) = 0
  satisfy M(y) M(z) M(y) = <y,z> M(y) - <Jy,z> M(Jy). With N(y) = M(y) + i M(Jy) the claim is N(y) N(z) = 0.
Proved here: J a s = <v_(a,s), e> is an orthogonal complex structure with the relations used in H2
(difference quotients of the Ozeki-Takeuchi equations along e), and H2 gives q_a(x) = <e,x> p_(J a)(x).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1

open scoped BigOperators Matrix

/-- The ten shape operators of the Ozeki-Takeuchi data of type (21, 10) have a common unit kernel vector. -/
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
 ∃ e : Fin 21 → ℝ, dp e e = 1 ∧ ∀ s, A s *ᵥ e = 0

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
    ∃ J : Matrix (Fin 10) (Fin 10) ℝ, J.transpose = -J ∧ J * J = -1 ∧
      ∀ a (x : Fin 21 → ℝ), ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k =
        (∑ i, e i * x i) * ∑ s, J a s * ∑ i, ∑ j, A s i j * x i * x j := by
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
  simp only [pp] at g4 hq ⊢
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
  refine ⟨J, hJt, hJJ, ?_⟩
  -- unit normal vectors
  have unit : ∀ y x, y ⬝ᵥ y = 1 → T y x x x = (e ⬝ᵥ x) * (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) := by
    intro y x hy
    have c0 : M y * M y * M y = M y := by rw [cube, hy, one_smul]
    have c0v : ∀ w, M y *ᵥ (M y *ᵥ (M y *ᵥ w)) = M y *ᵥ w := by
      intro w; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, c0]
    -- x in the range of M y
    have key : ∀ x, M y *ᵥ (M y *ᵥ x) = x → g y x = (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) • e := by
      intro x hx
      have ex : e ⬝ᵥ x = 0 := by rw [← hx]; exact eM _ _
      have pz : ∀ z, x ⬝ᵥ M z *ᵥ x = (y ⬝ᵥ z) * (x ⬝ᵥ M y *ᵥ x) + ((y ᵥ* J) ⬝ᵥ z) * (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) := by
        intro z
        have a1 := congrArg (fun X => (M y *ᵥ x) ⬝ᵥ X *ᵥ (M y *ᵥ x)) (R y z)
        have a2 : ∀ w, (M y *ᵥ x) ⬝ᵥ (M y *ᵥ w) = x ⬝ᵥ w := by
          intro w; rw [← mv_sym (hMs y), hx]
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          ← Matrix.mulVec_mulVec, hx, a2] at a1
        have f1 := congrArg (fun X => X *ᵥ x) (F1 y)
        simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec] at f1
        have a3 : M (y ᵥ* J) *ᵥ (M y *ᵥ x) = -(M y *ᵥ (M (y ᵥ* J) *ᵥ x)) := eq_neg_of_add_eq_zero_right f1
        rw [a3, dotProduct_neg, a2] at a1
        rw [a1, dotProduct_comm (M y *ᵥ x) x]; ring
      have h := g4 y x
      have t1 : ∀ s, (A s *ᵥ x) ⬝ᵥ ((M y * M y) *ᵥ x) = x ⬝ᵥ A s *ᵥ x := by
        intro s; rw [← Matrix.mulVec_mulVec, hx, dotProduct_comm]
      have t3 : (M y *ᵥ x) ⬝ᵥ (M y *ᵥ x) = x ⬝ᵥ x := by rw [mv_sym (hMs y), hx]
      have hyp : ∀ z, M y * M y * M z + M z * M y * M y = (y ⬝ᵥ y) • M z + (y ⬝ᵥ z) • M y +
          ((y ᵥ* J) ⬝ᵥ z) • M (y ᵥ* J) := by
        intro z
        have a := cube (y + z)
        have b := cube (y + (-1:ℝ) • z)
        have c := cube z
        have c4 : z ⬝ᵥ y = y ⬝ᵥ z := dotProduct_comm _ _
        rw [hadd] at a
        rw [hadd, hsm] at b
        simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, c4, smul_eq_mul] at a b
        have d : (2:ℝ) • (M y * M y * M z + M z * M y * M y) = (M y + M z) * (M y + M z) * (M y + M z) -
            (M y + (-1:ℝ) • M z) * (M y + (-1:ℝ) • M z) * (M y + (-1:ℝ) • M z) - (2:ℝ) • (M z * M z * M z)
            - (2:ℝ) • (M y * M z * M y) := by
          simp only [neg_smul, one_smul, two_smul]; noncomm_ring
        rw [a, b, c, R] at d
        have d2 : M y * M y * M z + M z * M y * M y = (1/2:ℝ) • ((2:ℝ) • (M y * M y * M z + M z * M y * M y)) := by
          rw [smul_smul]; norm_num
        rw [d2, d]; module
      have t4 : ∀ z, (M z *ᵥ x) ⬝ᵥ (M y *ᵥ x) = (y ⬝ᵥ z) * (x ⬝ᵥ x) := by
        intro z
        have a1 := congrArg (fun X => (M y *ᵥ x) ⬝ᵥ X *ᵥ x) (hyp z)
        have a2 : ∀ w, (M y *ᵥ x) ⬝ᵥ (M y *ᵥ (M y *ᵥ w)) = (M y *ᵥ x) ⬝ᵥ w := by
          intro w; rw [← mv_sym (hMs y), hx, mv_sym (hMs y)]
        have a3 : (M y *ᵥ x) ⬝ᵥ (M (y ᵥ* J) *ᵥ x) = 0 := by
          have f1 := congrArg (fun X => x ⬝ᵥ X *ᵥ x) (F1 y)
          simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, dotProduct_zero] at f1
          rw [← mv_sym (hMs y) x (M (y ᵥ* J) *ᵥ x), ← mv_sym (hMs (y ᵥ* J)) x (M y *ᵥ x),
            dotProduct_comm (M (y ᵥ* J) *ᵥ x)] at f1
          linarith
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
          ← Matrix.mulVec_mulVec, hx, a2, a3, hy, t3] at a1
        rw [dotProduct_comm]; linarith
      have t5 : ∀ s, (A s *ᵥ x) ⬝ᵥ (M y *ᵥ x) = y s * (x ⬝ᵥ x) := by
        intro s
        have k1 : M (Pi.single s 1) = A s := by
          rw [hM, Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
        have := t4 (Pi.single s 1)
        rw [k1] at this
        simp only [dotProduct_single, mul_one] at this
        exact this
      have hy' : ∑ s, y s * y s = 1 := hy
      simp only [t1, t3, t5, hy', pM y, mul_pow, ← Finset.sum_mul] at h
      have hy2 : ∑ s, y s ^ 2 = 1 := by rw [← hy']; exact Finset.sum_congr rfl fun i _ => by ring
      have h0 : ∑ s, (x ⬝ᵥ A s *ᵥ x) * (x ⬝ᵥ A s *ᵥ x) = ∑ s, (x ⬝ᵥ A s *ᵥ x) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      have h1 : ∑ s, (x ⬝ᵥ A s *ᵥ x) * (x ⬝ᵥ A s *ᵥ x) =
          (x ⬝ᵥ M y *ᵥ x) ^ 2 + (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) ^ 2 := by
        have a1 := pM (fun s => x ⬝ᵥ A s *ᵥ x) x
        rw [a1, pz]
        have a2 : y ⬝ᵥ (fun s => x ⬝ᵥ A s *ᵥ x) = x ⬝ᵥ M y *ᵥ x := pM y x
        have a3 : (y ᵥ* J) ⬝ᵥ (fun s => x ⬝ᵥ A s *ᵥ x) = x ⬝ᵥ M (y ᵥ* J) *ᵥ x := pM _ x
        rw [a2, a3]; ring
      rw [hy2, h0] at h
      rw [h0] at h1
      have h2 : g y x ⬝ᵥ g y x = (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) ^ 2 := by linarith
      have h3 : e ⬝ᵥ g y x = x ⬝ᵥ M (y ᵥ* J) *ᵥ x := by rw [gT]; exact (Tee y x).1
      have h4 : (g y x - (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) • e) ⬝ᵥ (g y x - (x ⬝ᵥ M (y ᵥ* J) *ᵥ x) • e) = 0 := by
        have h5 : g y x ⬝ᵥ e = x ⬝ᵥ M (y ᵥ* J) *ᵥ x := by rw [dotProduct_comm, h3]
        simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h2, h3, h5, he']
        ring
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h4)
    -- decompose
    have hxa : M y *ᵥ (M y *ᵥ (M y *ᵥ (M y *ᵥ x))) = M y *ᵥ (M y *ᵥ x) := by rw [c0v]
    have g2' : ∀ w, 3 * T y (M y *ᵥ (M y *ᵥ w)) w w = 2 * T y w w w := by
      intro w
      have := g2 y w
      have hy' : ∑ s, y s * y s = 1 := hy
      rw [hy', ← Matrix.mulVec_mulVec] at this
      linarith
    obtain ⟨a, ha⟩ : ∃ a, a = M y *ᵥ (M y *ᵥ x) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = x - a := ⟨_, rfl⟩
    have hx : x = a + b := by rw [hb]; abel
    have ha2 : M y *ᵥ (M y *ᵥ a) = a := by rw [ha, hxa]
    have hMb : M y *ᵥ b = 0 := by rw [hb, ha, Matrix.mulVec_sub, c0v, sub_self]
    have hKb : M (y ᵥ* J) *ᵥ b = 0 := by
      have : (M (y ᵥ* J) *ᵥ b) ⬝ᵥ (M (y ᵥ* J) *ᵥ b) = 0 := by
        rw [mv_sym (hMs _), Matrix.mulVec_mulVec, F3, ← Matrix.mulVec_mulVec, hMb]; simp
      exact dotProduct_self_eq_zero.1 this
    have ea : e ⬝ᵥ a = 0 := by rw [ha]; exact eM _ _
    have q1 := g2' b
    have q2 := g2' a
    have q3 := g2' (a + b)
    have q4 := gT y a b
    rw [key a ha2, dotProduct_smul, smul_eq_mul, dotProduct_comm b e] at q4
    rw [ha2] at q2
    rw [hMb, Matrix.mulVec_zero, Tz] at q1
    rw [Matrix.mulVec_add, hMb, add_zero, ha2] at q3
    have u1 := T12 y a b a
    have u2 := T23 y a a b
    have u3 := T23 y b a b
    have u4 := T12 y a b b
    have rhs : (a + b) ⬝ᵥ M (y ᵥ* J) *ᵥ (a + b) = a ⬝ᵥ M (y ᵥ* J) *ᵥ a := by
      rw [Matrix.mulVec_add, hKb, add_zero, add_dotProduct, ← mv_sym (hMs _) b a, hKb, zero_dotProduct, add_zero]
    rw [hx, rhs, dotProduct_add, ea, zero_add]
    simp only [Tadd, Tadd2, Tadd3] at q3 ⊢
    linarith
  intro a x
  have k1 : (Pi.single a 1 : Fin 10 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by simp
  have k2 := unit (Pi.single a 1) x k1
  rw [← Tq, ← pM] at k2
  have k3 : ∑ b, (Pi.single a 1 : Fin 10 → ℝ) b * ∑ i, ∑ j, ∑ k, Q b i j k * x i * x j * x k =
      ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k := by
    rw [Finset.sum_eq_single a] <;> simp +contextual [Pi.single_apply]
  rw [k3] at k2
  rw [k2]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by simp

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 A Q v
  have h1' := h1 A Q v
  dsimp only at h1' ⊢
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  obtain ⟨e, he, hAe⟩ := h1' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  obtain ⟨J, hJ, hJJ, hq⟩ := core A Q v e h2 a1 a2 a3 a5 a6 a7 a8 a11 he hAe
  exact ⟨e, J, he, hAe, hJ, hJJ, hq⟩

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1

import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-
Isometric points for the Ozeki-Takeuchi data of type (21, 10), reduced to a problem on ten matrices of size 15 x 6.
* H1 (geometry): an isometric point lies in a six-dimensional space X of isometric points.
* H2 (algebra): the block problem A_s = (0, B_s^T; B_s, 0), B_s of size 15 x 6, has no solution.
Proved here: with X, the trace condition gives A_s = (0, B_s^T; B_s, 0) for R^21 = X + X^perp, the vectors v_as are
orthogonal to X, and the equations take the block form in H2 (r in X, f in X^perp, all equations divided by constants).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open scoped BigOperators Matrix

/-- If the Ozeki-Takeuchi data of type (21, 10) with the ideal relation have an isometric point, then there is a
six-dimensional space X with p = 0 on X on which each M(y) is |y| times an isometry. -/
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
 (∃ x : Fin 21 → ℝ, dp x x = 1 ∧ (∀ s, dp (A s *ᵥ x) x = 0) ∧
  ∀ s t, dp (A s *ᵥ x) (A t *ᵥ x) = if s = t then 1 else 0) →
 ∃ X : Fin 6 → Fin 21 → ℝ, (∀ i j, dp (X i) (X j) = if i = j then 1 else 0) ∧ (∀ s i j, dp (A s *ᵥ X i) (X j) = 0) ∧
  ∀ y i j, dp (M y *ᵥ X i) (M y *ᵥ X j) = if i = j then dy y y else 0

/-- Block problem: ten matrices B_s of size 15 x 6 with |B(y) r| = |y| |r| and vectors v_as in R^15 with
B_s^T v_at + B_t^T v_as = 0 do not satisfy the Ozeki-Takeuchi equations. -/
def H2 : Prop :=
 ¬ ∃ (B : Fin 10 → Matrix (Fin 15) (Fin 6) ℝ) (v : Fin 10 → Fin 10 → Fin 15 → ℝ),
 (∀ y : Fin 10 → ℝ, (∑ s, y s • B s).transpose * (∑ s, y s • B s) = (y ⬝ᵥ y) • 1) ∧
 (∀ a s t, (B s).transpose *ᵥ v a t + (B t).transpose *ᵥ v a s = 0) ∧
 ∀ (y : Fin 10 → ℝ) (r : Fin 6 → ℝ) (f : Fin 15 → ℝ),
 let w s := ∑ a, y a • v a s
 let C := ∑ s, y s • B s
 let n s := f ⬝ᵥ B s *ᵥ r
 let h := C.transpose *ᵥ f
 let G := ∑ s, (w s ⬝ᵥ f) • ((B s).transpose *ᵥ f)
 let K := ∑ s, (n s • w s + (w s ⬝ᵥ f) • B s *ᵥ r)
 h ⬝ᵥ G + (C *ᵥ r) ⬝ᵥ K = 0 ∧ (C *ᵥ h) ⬝ᵥ K = (y ⬝ᵥ y) * ∑ s, (w s ⬝ᵥ f) * n s ∧
 (f ⬝ᵥ C *ᵥ r) ^ 2 + G ⬝ᵥ G + K ⬝ᵥ K + (y ⬝ᵥ y) * ∑ s, n s ^ 2 - 2 * ∑ s, n s * ((B s *ᵥ r) ⬝ᵥ C *ᵥ h) -
  (r ⬝ᵥ r + f ⬝ᵥ f) * (h ⬝ᵥ h + (y ⬝ᵥ y) * (r ⬝ᵥ r)) +
  ∑ s, (((B s).transpose *ᵥ f) ⬝ᵥ h + (B s *ᵥ r) ⬝ᵥ C *ᵥ r) ^ 2 = 0 ∧
 ∑ a, n a * ∑ s, (v a s ⬝ᵥ f) * n s = 0 ∧
 (∑ a, (∑ s, (v a s ⬝ᵥ f) * n s) ^ 2) + (∑ s, n s • ((B s).transpose *ᵥ f)) ⬝ᵥ (∑ s, n s • ((B s).transpose *ᵥ f)) +
  (∑ s, n s • B s *ᵥ r) ⬝ᵥ (∑ s, n s • B s *ᵥ r) = (r ⬝ᵥ r + f ⬝ᵥ f) * ∑ s, n s ^ 2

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

theorem grad (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (v : Fin 10 → Fin 10 → Fin 21 → ℝ) (hA : ∀ s, (A s).transpose = A s)
    (hQ : ∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j)
    (hq : ∀ a (x : Fin 21 → ℝ), ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k = ∑ s, (v a s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x))
    (y : Fin 10 → ℝ) (x : Fin 21 → ℝ) :
    (fun i => ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) =
      ∑ s, ((x ⬝ᵥ A s *ᵥ x) • (∑ a, y a • v a s) + (2 * ((∑ a, y a • v a s) ⬝ᵥ x)) • A s *ᵥ x) := by
  obtain ⟨T, Tadd, T12, T23, Tg, Tq⟩ := trilin Q hQ
  obtain ⟨w, hw⟩ : ∃ w : Fin 10 → Fin 21 → ℝ, ∀ s, w s = ∑ a, y a • v a s := ⟨_, fun _ => rfl⟩
  simp only [← hw]
  have cub : ∀ x, T y x x x = ∑ s, (w s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x) := by
    intro x
    rw [← Tq]
    simp only [hq, hw, Finset.mul_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  have Tadd2 : ∀ y a b c d, T y a (b + d) c = T y a b c + T y a d c := by
    intro y a b c d; rw [T12, Tadd, T12 y b, T12 y d]
  have Tadd3 : ∀ y a b c d, T y a b (c + d) = T y a b c + T y a b d := by
    intro y a b c d; rw [T23, Tadd2, T23 y a c, T23 y a d]
  have key : ∀ d, 3 * T y d x x = ∑ s, ((x ⬝ᵥ A s *ᵥ x) * (w s ⬝ᵥ d) + 2 * (w s ⬝ᵥ x) * (d ⬝ᵥ A s *ᵥ x)) := by
    intro d
    have c1 := cub (x + d)
    have c2 := cub (x + d + d)
    have c3 := cub x
    have c4 := cub d
    have sy : ∀ s, d ⬝ᵥ A s *ᵥ x = x ⬝ᵥ A s *ᵥ d := by intro s; rw [← mv_sym (hA s), dotProduct_comm]
    have t1 : T y x d x = T y d x x := T12 _ _ _ _
    have t2 : T y x x d = T y d x x := by rw [T23, T12]
    have t3 : T y d x d = T y x d d := T12 _ _ _ _
    have t4 : T y d d x = T y x d d := by rw [T23, T12]
    have u : ∑ s, ((x ⬝ᵥ A s *ᵥ x) * (w s ⬝ᵥ d) + 2 * (w s ⬝ᵥ x) * (d ⬝ᵥ A s *ᵥ x)) =
        (1/2) * (4 * ∑ s, (w s ⬝ᵥ (x + d)) * ((x + d) ⬝ᵥ A s *ᵥ (x + d)) -
          ∑ s, (w s ⬝ᵥ (x + d + d)) * ((x + d + d) ⬝ᵥ A s *ᵥ (x + d + d)) -
          3 * ∑ s, (w s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x) + 4 * ∑ s, (w s ⬝ᵥ d) * (d ⬝ᵥ A s *ᵥ d)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, sy]
      ring
    rw [u, ← c1, ← c2, ← c3, ← c4]
    simp only [Tadd, Tadd2, Tadd3, t1, t2, t3, t4]
    ring
  ext i
  have h := Tg y x (Pi.single i 1)
  rw [key] at h
  have h' : ∑ j, (Pi.single i 1 : Fin 21 → ℝ) j * (∑ a, y a * (3 * ∑ k, ∑ l, Q a j k l * x k * x l)) =
      ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k) := by
    rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply]
  rw [h'] at h
  rw [h, Finset.sum_apply]
  exact Finset.sum_congr rfl fun s _ => by simp

theorem frame (X : Fin 6 → Fin 21 → ℝ) (o : ∀ i j, X i ⬝ᵥ X j = if i = j then 1 else 0) :
    ∃ U : Matrix (Fin 21) (Fin 6 ⊕ Fin 15) ℝ, U.transpose * U = 1 ∧ U * U.transpose = 1 ∧ ∀ i k, U k (Sum.inl i) = X i k := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 6 ⊕ Fin 15 → EuclideanSpace ℝ (Fin 21),
      u = Sum.elim (fun i => WithLp.toLp 2 (X i)) (fun _ => 0) := ⟨_, rfl⟩
  have hin : ∀ a b : Fin 21 → ℝ, inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 b) = a ⬝ᵥ b := by
    intro a b; simp [PiLp.inner_apply, dotProduct, mul_comm]
  have on : Orthonormal ℝ ((Set.range (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 15)).domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    have e : inner ℝ (u (Sum.inl i)) (u (Sum.inl j)) = if i = j then (1:ℝ) else 0 := by
      rw [hu]; exact (hin _ _).trans (o i j)
    refine e.trans ?_
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hij, if_neg]
      intro hh; exact hij (Sum.inl_injective (Subtype.ext_iff.1 hh))
  obtain ⟨b, hb⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simp)
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 21) (Fin 6 ⊕ Fin 15) ℝ, ∀ k j, U k j = b j k := ⟨fun k j => b j k, fun _ _ => rfl⟩
  have h1 : U.transpose * U = 1 := by
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [PiLp.inner_apply] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hU, Matrix.one_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  refine ⟨U, h1, ?_, ?_⟩
  · exact (Matrix.mul_eq_one_comm_of_equiv (finSumFinEquiv (m := 6) (n := 15))).1 h1
  · intro i k
    rw [hU, hb _ ⟨i, rfl⟩, hu]; rfl

theorem block (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (v : Fin 10 → Fin 10 → Fin 21 → ℝ)
    (p : Fin 10 → (Fin 21 → ℝ) → ℝ) (q : Fin 10 → (Fin 21 → ℝ) → ℝ) (g : (Fin 10 → ℝ) → (Fin 21 → ℝ) → Fin 21 → ℝ)
    (M : (Fin 10 → ℝ) → Matrix (Fin 21) (Fin 21) ℝ) (hM : ∀ y, M y = ∑ s, y s • A s)
    (hA : ∀ s, (A s).transpose = A s) (hp : ∀ s x, p s x = x ⬝ᵥ A s *ᵥ x)
    (hg : ∀ y x, g y x = ∑ s, ((x ⬝ᵥ A s *ᵥ x) • (∑ a, y a • v a s) + (2 * ((∑ a, y a • v a s) ⬝ᵥ x)) • A s *ᵥ x))
    (htr : ∀ y, (M y * M y).trace = 12 * (y ⬝ᵥ y))
    (g6 : ∀ y x, (M y *ᵥ x) ⬝ᵥ (g y x) = 0)
    (g7 : ∀ y x, ((M y * M y) *ᵥ x) ⬝ᵥ (g y x) = 2 * (y ⬝ᵥ y) * ∑ a, y a * q a x)
    (g8 : ∀ y x, (∑ s, y s * p s x) ^ 2 + (∑ i, g y x i ^ 2) + 3 * (y ⬝ᵥ y) * (∑ s, p s x ^ 2) -
      4 * (∑ s, p s x * ((A s *ᵥ x) ⬝ᵥ ((M y * M y) *ᵥ x))) - 4 * (x ⬝ᵥ x) * (∑ i, (M y *ᵥ x) i ^ 2) +
      4 * (∑ s, ((A s *ᵥ x) ⬝ᵥ (M y *ᵥ x)) ^ 2) = 0)
    (g9 : ∀ x, ∑ s, p s x * q s x = 0)
    (g10 : ∀ x, (∑ s, q s x ^ 2) + (∑ i, (∑ s, p s x * (A s *ᵥ x) i) ^ 2) = (x ⬝ᵥ x) * ∑ s, p s x ^ 2)
    (hq : ∀ a x, q a x = ∑ s, (v a s ⬝ᵥ x) * p s x)
    (hv : ∀ a s t, A s *ᵥ v a t + A t *ᵥ v a s = 0)
    (X : Fin 6 → Fin 21 → ℝ) (o : ∀ i j, X i ⬝ᵥ X j = if i = j then 1 else 0)
    (o1 : ∀ s i j, (A s *ᵥ X i) ⬝ᵥ X j = 0)
    (o2 : ∀ y i j, (M y *ᵥ X i) ⬝ᵥ (M y *ᵥ X j) = if i = j then y ⬝ᵥ y else 0) : ¬ H2 := by
  have sq : ∀ {m : ℕ} (w : Fin m → ℝ), ∑ i, w i ^ 2 = w ⬝ᵥ w := fun w => Finset.sum_congr rfl fun i _ => by ring
  have single : ∀ s, M (Pi.single s 1) = A s := by
    intro s; rw [hM, Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
  have hadd : ∀ y z, M (y + z) = M y + M z := by
    intro y z; simp only [hM, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have o3 : ∀ y s i, (A s *ᵥ X i) ⬝ᵥ (M y *ᵥ X i) = y s := by
    intro y s i
    have e1 := o2 (y + Pi.single s 1) i i
    have e2 := o2 y i i
    have e3 := o2 (Pi.single s 1) i i
    rw [hadd] at e1
    simp only [if_true, Matrix.add_mulVec, dotProduct_add, add_dotProduct, single, dotProduct_single, single_dotProduct,
      Pi.single_eq_same, Pi.add_apply, mul_one, one_mul] at e1 e2 e3
    rw [dotProduct_comm (M y *ᵥ X i) (A s *ᵥ X i)] at e1
    linarith
  -- v is orthogonal to X
  have vX : ∀ a t i, v a t ⬝ᵥ X i = 0 := by
    intro a t i
    have pz : ∀ s, X i ⬝ᵥ A s *ᵥ X i = 0 := by intro s; rw [dotProduct_comm]; exact o1 s i i
    have h := g8 (Pi.single a 1) (X i)
    have n0 : ∑ s, (Pi.single a 1 : Fin 10 → ℝ) s ^ 2 = (Pi.single a 1 : Fin 10 → ℝ) ⬝ᵥ Pi.single a 1 := sq _
    simp only [hp, pz, o3, sq, o2, o, if_true, n0] at h
    have h0 : g (Pi.single a 1) (X i) ⬝ᵥ g (Pi.single a 1) (X i) = 0 := by
      have z0 : ((fun _ => 0 : Fin 10 → ℝ) ⬝ᵥ fun _ => 0) = 0 := by simp [dotProduct]
      simp only [mul_zero, Finset.sum_const_zero, zero_mul, z0] at h
      linarith
    have h1 := dotProduct_self_eq_zero.1 h0
    rw [hg] at h1
    have h2 := congrArg (fun z => (A t *ᵥ X i) ⬝ᵥ z) h1
    have wa : ∀ s, ∑ b, (Pi.single a 1 : Fin 10 → ℝ) b • v b s = v a s := by
      intro s; rw [Finset.sum_eq_single a] <;> simp +contextual [Pi.single_apply]
    have o4 : ∀ s, (A t *ᵥ X i) ⬝ᵥ (A s *ᵥ X i) = if t = s then 1 else 0 := by
      intro s; rw [← single s, o3, Pi.single_apply]
    simp only [pz, wa, zero_smul, zero_add, dotProduct_sum, dotProduct_smul, o4, dotProduct_zero, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
    linarith
  obtain ⟨U, U1, U2, UX⟩ := frame X o
  obtain ⟨S, hS⟩ : ∃ S : Fin 10 → Matrix (Fin 6 ⊕ Fin 15) (Fin 6 ⊕ Fin 15) ℝ, ∀ s, S s = U.transpose * A s * U :=
    ⟨_, fun _ => rfl⟩
  have Sent : ∀ s j k, S s j k = (fun l => U l j) ⬝ᵥ (A s *ᵥ fun l => U l k) := by
    intro s j k
    rw [hS, Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have Ssym : ∀ s, (S s).transpose = S s := by
    intro s; rw [hS]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]
  have UXf : ∀ i, (fun l => U l (Sum.inl i)) = X i := fun i => funext fun k => UX i k
  have S11 : ∀ s i j, S s (Sum.inl i) (Sum.inl j) = 0 := by
    intro s i j; rw [Sent, UXf, UXf, dotProduct_comm]; exact o1 s j i
  obtain ⟨B, hB⟩ : ∃ B : Fin 10 → Matrix (Fin 15) (Fin 6) ℝ, ∀ s j i, B s j i = S s (Sum.inr j) (Sum.inl i) :=
    ⟨fun s j i => S s (Sum.inr j) (Sum.inl i), fun _ _ _ => rfl⟩
  have AU : ∀ s z, A s *ᵥ (U *ᵥ z) = U *ᵥ (S s *ᵥ z) := by
    intro s z
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, U2, Matrix.one_mul]
  have UU : ∀ z z', (U *ᵥ z) ⬝ᵥ (U *ᵥ z') = z ⬝ᵥ z' := by
    intro z z'
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, U1, Matrix.one_mulVec]
  have Ue : ∀ i, U *ᵥ Pi.single (Sum.inl i) 1 = X i := by
    intro i; rw [← UXf]; ext k; simp
  -- columns of B(y)
  have BB : ∀ y : Fin 10 → ℝ, (∑ s, y s • B s).transpose * (∑ s, y s • B s) = (y ⬝ᵥ y) • 1 := by
    intro y
    ext i j
    have h := o2 y i j
    have MU : ∀ i, M y *ᵥ X i = U *ᵥ (∑ s, y s • (S s *ᵥ Pi.single (Sum.inl i) 1)) := by
      intro i
      rw [← Ue, hM, Matrix.sum_mulVec, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec, AU, Matrix.mulVec_smul]
    rw [MU, MU, UU] at h
    simp only [dotProduct, Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      S11, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add] at h
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, hB, smul_eq_mul]
    rw [h, Matrix.one_apply]
    simp [dotProduct]
  have S22 : ∀ s j k, S s (Sum.inr j) (Sum.inr k) = 0 := by
    intro s
    have h := htr (Pi.single s 1)
    rw [single] at h
    have e1 : (A s * A s).trace = (S s * S s).trace := by
      have : S s * S s = U.transpose * (A s * A s * U) := by
        rw [hS]
        calc U.transpose * A s * U * (U.transpose * A s * U) = U.transpose * A s * (U * U.transpose) * (A s * U) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [U2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm U.transpose, Matrix.mul_assoc (A s * A s), U2, Matrix.mul_one]
    have sy : ∀ a b, S s a b = S s b a := fun a b => congrFun (congrFun (Ssym s) b) a
    have b1 := BB (Pi.single s 1)
    have b2 : ∑ t, (Pi.single s 1 : Fin 10 → ℝ) t • B t = B s := by
      rw [Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
    rw [b2] at b1
    have b3 : ∑ i, ∑ j, S s (Sum.inr j) (Sum.inl i) ^ 2 = 6 := by
      have := congrArg Matrix.trace b1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, hB] at this
      simp only [pow_two, this]
      simp
    have b4 : (S s * S s).trace = ∑ i, ∑ j, S s (Sum.inr j) (Sum.inl i) ^ 2 + (∑ i, ∑ j, S s (Sum.inr j) (Sum.inl i) ^ 2 +
        ∑ j, ∑ k, S s (Sum.inr j) (Sum.inr k) ^ 2) := by
      have q1 : ∑ i, ∑ j, S s (Sum.inl i) (Sum.inr j) * S s (Sum.inr j) (Sum.inl i) =
          ∑ i, ∑ j, S s (Sum.inr j) (Sum.inl i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [sy (Sum.inl i) (Sum.inr j)]; ring
      have q2 : ∑ j, ∑ i, S s (Sum.inr j) (Sum.inl i) * S s (Sum.inl i) (Sum.inr j) =
          ∑ i, ∑ j, S s (Sum.inr j) (Sum.inl i) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [sy (Sum.inl i) (Sum.inr j)]; ring
      have q3 : ∑ j, ∑ k, S s (Sum.inr j) (Sum.inr k) * S s (Sum.inr k) (Sum.inr j) =
          ∑ j, ∑ k, S s (Sum.inr j) (Sum.inr k) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [sy (Sum.inr j) (Sum.inr i)]; ring
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, S11, mul_zero,
        Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
      linarith [q1, q2, q3]
    rw [e1, b4, b3] at h
    have h0 : ∑ j, ∑ k, S s (Sum.inr j) (Sum.inr k) ^ 2 = 0 := by
      simp only [dotProduct_single, Pi.single_eq_same, mul_one] at h
      linarith
    intro j k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)).1 h0 j (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).1 h1 k (Finset.mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  have Sz : ∀ s r f, S s *ᵥ Sum.elim r f = Sum.elim ((B s).transpose *ᵥ f) (B s *ᵥ r) := by
    intro s r f
    have : S s = Matrix.fromBlocks 0 (B s).transpose (B s) 0 := by
      ext (i | j) (k | l)
      · exact S11 s i k
      · rw [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, hB]
        exact congrFun (congrFun (Ssym s) (Sum.inr l)) (Sum.inl i)
      · rw [Matrix.fromBlocks_apply₂₁, hB]
      · exact S22 s j l
    rw [this, Matrix.fromBlocks_mulVec]
    simp
  obtain ⟨v', hv'⟩ : ∃ v' : Fin 10 → Fin 10 → Fin 15 → ℝ, ∀ a s j, v' a s j = (U.transpose *ᵥ v a s) (Sum.inr j) :=
    ⟨_, fun _ _ _ => rfl⟩
  have vU : ∀ a s, v a s = U *ᵥ Sum.elim (0 : Fin 6 → ℝ) (v' a s) := by
    intro a s
    have : U.transpose *ᵥ v a s = Sum.elim (0 : Fin 6 → ℝ) (v' a s) := by
      ext (i | j)
      · have := vX a s i
        rw [← UXf, dotProduct_comm] at this
        exact this
      · exact (hv' a s j).symm
    rw [← this, Matrix.mulVec_mulVec, U2, Matrix.one_mulVec]
  have Uinj : ∀ z z', U *ᵥ z = U *ᵥ z' → z = z' := by
    intro z z' h
    have := congrArg (fun x => U.transpose *ᵥ x) h
    simpa only [Matrix.mulVec_mulVec, U1, Matrix.one_mulVec] using this
  have el : ∀ (r r' : Fin 6 → ℝ) (f f' : Fin 15 → ℝ), Sum.elim r f ⬝ᵥ Sum.elim r' f' = r ⬝ᵥ r' + f ⬝ᵥ f' := by
    intro r r' f f'; simp [dotProduct, Fintype.sum_sum_type]
  have eadd : ∀ (r r' : Fin 6 → ℝ) (f f' : Fin 15 → ℝ), Sum.elim r f + Sum.elim r' f' = Sum.elim (r + r') (f + f') := by
    intro r r' f f'; ext (i | j) <;> rfl
  have esm : ∀ (c : ℝ) (r : Fin 6 → ℝ) (f : Fin 15 → ℝ), c • Sum.elim r f = Sum.elim (c • r) (c • f) := by
    intro c r f; ext (i | j) <;> rfl
  have esum : ∀ (r : Fin 10 → Fin 6 → ℝ) (f : Fin 10 → Fin 15 → ℝ), ∑ s, Sum.elim (r s) (f s) = Sum.elim (∑ s, r s) (∑ s, f s) := by
    intro r f; ext (i | j) <;> simp [Finset.sum_apply]
  have neg0 : ∀ (r : Fin 6 → ℝ) (f : Fin 15 → ℝ), Sum.elim r f = 0 → r = 0 := by
    intro r f h; ext i; exact congrFun h (Sum.inl i)
  intro hH2
  refine hH2 ⟨B, v', BB, ?_, ?_⟩
  · intro a s t
    have h := hv a s t
    rw [vU a t, vU a s, AU, AU, Sz, Sz, ← Matrix.mulVec_add, eadd] at h
    have h2 := Uinj _ 0 (by rw [h, Matrix.mulVec_zero])
    exact neg0 _ _ h2
  intro y r f w C n h G K
  obtain ⟨x, hx⟩ : ∃ x, x = U *ᵥ Sum.elim r f := ⟨_, rfl⟩
  have Cr : ∀ r, C *ᵥ r = ∑ s, y s • B s *ᵥ r := by
    intro r; simp only [C, Matrix.sum_mulVec, Matrix.smul_mulVec]
  have Cf : ∀ f, C.transpose *ᵥ f = ∑ s, y s • (B s).transpose *ᵥ f := by
    intro f; simp only [C, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mulVec, Matrix.smul_mulVec]
  have Ax : ∀ s, A s *ᵥ x = U *ᵥ Sum.elim ((B s).transpose *ᵥ f) (B s *ᵥ r) := by intro s; rw [hx, AU, Sz]
  have MU : ∀ r f, M y *ᵥ (U *ᵥ Sum.elim r f) = U *ᵥ Sum.elim (C.transpose *ᵥ f) (C *ᵥ r) := by
    intro r f
    rw [hM, Matrix.sum_mulVec, Cr, Cf, ← esum, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec, AU, Sz, ← esm, Matrix.mulVec_smul]
  have Mx : M y *ᵥ x = U *ᵥ Sum.elim h (C *ᵥ r) := by rw [hx, MU]
  have CC : C.transpose *ᵥ (C *ᵥ r) = (y ⬝ᵥ y) • r := by
    rw [Matrix.mulVec_mulVec, BB y, Matrix.smul_mulVec, Matrix.one_mulVec]
  have MMx : (M y * M y) *ᵥ x = U *ᵥ Sum.elim ((y ⬝ᵥ y) • r) (C *ᵥ h) := by
    rw [← Matrix.mulVec_mulVec, Mx, MU, CC]
  have adj : ∀ s r f, ((B s).transpose *ᵥ f) ⬝ᵥ r = f ⬝ᵥ B s *ᵥ r := by
    intro s r f; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have px : ∀ s, x ⬝ᵥ A s *ᵥ x = 2 * n s := by
    intro s
    rw [Ax, hx, UU, el, dotProduct_comm r, adj]; ring
  have wU : ∀ s, ∑ a, y a • v a s = U *ᵥ Sum.elim (0 : Fin 6 → ℝ) (w s) := by
    intro s
    have : (Sum.elim (0 : Fin 6 → ℝ) (w s) : Fin 6 ⊕ Fin 15 → ℝ) = ∑ a, y a • Sum.elim (0 : Fin 6 → ℝ) (v' a s) := by
      simp only [esm, esum, w, smul_zero, Finset.sum_const_zero]
    rw [this, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [vU, Matrix.mulVec_smul]
  have vx : ∀ a s, v a s ⬝ᵥ x = v' a s ⬝ᵥ f := by
    intro a s; rw [vU, hx, UU, el, zero_dotProduct, zero_add]
  have wx : ∀ s, (U *ᵥ Sum.elim (0 : Fin 6 → ℝ) (w s)) ⬝ᵥ x = w s ⬝ᵥ f := by
    intro s; rw [hx, UU, el, zero_dotProduct, zero_add]
  have gx : g y x = (2:ℝ) • U *ᵥ Sum.elim G K := by
    rw [hg]
    have : (Sum.elim G K : Fin 6 ⊕ Fin 15 → ℝ) = ∑ s, (n s • Sum.elim (0 : Fin 6 → ℝ) (w s) +
        (w s ⬝ᵥ f) • Sum.elim ((B s).transpose *ᵥ f) (B s *ᵥ r)) := by
      simp only [esm, eadd, esum, smul_zero, zero_add, G, K]
    rw [this, Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [px, wU, wx, Ax, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul, smul_smul]
  have xx : x ⬝ᵥ x = r ⬝ᵥ r + f ⬝ᵥ f := by rw [hx, UU, el]
  have qx : ∀ a, q a x = 2 * ∑ s, (v' a s ⬝ᵥ f) * n s := by
    intro a; rw [hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [vx, hp, px]; ring
  have CrCr : (C *ᵥ r) ⬝ᵥ (C *ᵥ r) = (y ⬝ᵥ y) * (r ⬝ᵥ r) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, CC, smul_dotProduct, smul_eq_mul]
  have yq : ∑ a, y a * q a x = 2 * ∑ s, (w s ⬝ᵥ f) * n s := by
    simp only [qx, w, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  have rG : r ⬝ᵥ G = ∑ s, (w s ⬝ᵥ f) * n s := by
    simp only [G, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_comm r, adj]
  have yn : ∑ s, y s * n s = f ⬝ᵥ C *ᵥ r := by
    rw [Cr, dotProduct_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_smul, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := g6 y x
    rw [Mx, gx, dotProduct_smul, UU, el, smul_eq_mul] at e
    linarith
  · have e := g7 y x
    rw [MMx, gx, dotProduct_smul, UU, el, smul_eq_mul, yq, smul_dotProduct, smul_eq_mul, rG] at e
    linarith
  · have e := g8 y x
    have s1 : ∑ s, y s * p s x = 2 * (f ⬝ᵥ C *ᵥ r) := by
      rw [← yn, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hp, px]; ring
    have s2 : ∑ s, p s x ^ 2 = 4 * ∑ s, n s ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hp, px]; ring
    have s3 : ∑ s, p s x * ((A s *ᵥ x) ⬝ᵥ ((M y * M y) *ᵥ x)) =
        2 * ((y ⬝ᵥ y) * ∑ s, n s ^ 2) + 2 * ∑ s, n s * ((B s *ᵥ r) ⬝ᵥ C *ᵥ h) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hp, px, MMx, Ax, UU, el, dotProduct_smul, smul_eq_mul, adj]
      change 2 * n s * ((y ⬝ᵥ y) * n s + _) = _
      ring
    have s4 : ∀ s, (A s *ᵥ x) ⬝ᵥ (M y *ᵥ x) = ((B s).transpose *ᵥ f) ⬝ᵥ h + (B s *ᵥ r) ⬝ᵥ C *ᵥ r := by
      intro s; rw [Ax, Mx, UU, el]
    have s5 : g y x ⬝ᵥ g y x = 4 * (G ⬝ᵥ G + K ⬝ᵥ K) := by
      rw [gx, dotProduct_smul, smul_dotProduct, UU, el, smul_eq_mul, smul_eq_mul]; ring
    have s6 : (M y *ᵥ x) ⬝ᵥ (M y *ᵥ x) = h ⬝ᵥ h + (y ⬝ᵥ y) * (r ⬝ᵥ r) := by rw [Mx, UU, el, CrCr]
    rw [s1, s2, s3, sq (g y x), sq (M y *ᵥ x), s5, s6, xx] at e
    simp only [s4] at e
    linarith
  · have e := g9 x
    have : ∑ s, p s x * q s x = 4 * ∑ a, n a * ∑ s, (v' a s ⬝ᵥ f) * n s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hp, px, qx]; ring
    rw [this] at e
    linarith
  · have e := g10 x
    have s1 : ∑ s, q s x ^ 2 = 4 * ∑ a, (∑ s, (v' a s ⬝ᵥ f) * n s) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [qx]; ring
    have s2 : ∑ s, p s x ^ 2 = 4 * ∑ s, n s ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hp, px]; ring
    have s3 : (fun i => ∑ s, p s x * (A s *ᵥ x) i) =
        (2:ℝ) • U *ᵥ Sum.elim (∑ s, n s • ((B s).transpose *ᵥ f)) (∑ s, n s • B s *ᵥ r) := by
      have : (Sum.elim (∑ s, n s • ((B s).transpose *ᵥ f)) (∑ s, n s • B s *ᵥ r) : Fin 6 ⊕ Fin 15 → ℝ) =
          ∑ s, n s • Sum.elim ((B s).transpose *ᵥ f) (B s *ᵥ r) := by simp only [esm, esum]
      rw [this, Matrix.mulVec_sum, Finset.smul_sum]
      ext i
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hp, px, Matrix.mulVec_smul, ← Ax, smul_smul]; rfl
    have s4 : ∑ i, (∑ s, p s x * (A s *ᵥ x) i) ^ 2 = 4 * ((∑ s, n s • ((B s).transpose *ᵥ f)) ⬝ᵥ
        (∑ s, n s • ((B s).transpose *ᵥ f)) + (∑ s, n s • B s *ᵥ r) ⬝ᵥ (∑ s, n s • B s *ᵥ r)) := by
      have := sq (fun i => ∑ s, p s x * (A s *ᵥ x) i)
      rw [this, s3, dotProduct_smul, smul_dotProduct, UU, el, smul_eq_mul, smul_eq_mul]; ring
    rw [s1, s2, s4, xx] at e
    linarith

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 A Q v p q g M dy dp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hx
  obtain ⟨X, o, o1, o2⟩ := h1 A Q v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hx
  have pp : ∀ s (x : Fin 21 → ℝ), p s x = x ⬝ᵥ A s *ᵥ x := by
    intro s x
    simp only [p, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine block A v p q g M (fun _ => rfl) a1 pp (fun y x => ?_) a5 a6 a7 a8 a9 a10 a11 a12 X o o1 o2 h2
  refine grad A Q v a1 a2 (fun a x => ?_) y x
  have := a11 a x
  simp only [pp] at this
  exact this

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
Common unit kernel vector of the ten shape operators for the Ozeki-Takeuchi data of type (21, 10), split by isometric points.
An isometric point is a unit vector x with p(x) = 0 such that the ten vectors A_s x are orthonormal.
The other isoparametric family of this type (FKM (6,9), focal manifold M_-) has such points for each pair (y, z);
the homogeneous model has none.
* H1 (one pair): if V(y,y) is not zero, then there is a common unit kernel vector or an isometric point.
* H2 (one point): the linear ideal relation q_a = sum <v_as,x> p_s with A_s v_at + A_t v_as = 0 excludes isometric points.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators Matrix

/-- For an anticommuting square-matching pair (y, z) with V(y,y) not zero, the ten shape operators have a common unit
kernel vector, or there is an isometric point: a unit zero x of all p_s for which the vectors A_s x are orthonormal. -/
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
 ∑ a, ∑ s, (y a * y s) • v a s ≠ 0 → (∃ e : Fin 21 → ℝ, dp e e = 1 ∧ ∀ s, A s *ᵥ e = 0) ∨
 (∃ x : Fin 21 → ℝ, dp x x = 1 ∧ (∀ s, dp (A s *ᵥ x) x = 0) ∧
  ∀ s t, dp (A s *ᵥ x) (A t *ᵥ x) = if s = t then 1 else 0)

/-- Ozeki-Takeuchi data of type (21, 10) with the ideal relation q_a = sum <v_as,x> p_s and the skew relation
A_s v_at + A_t v_as = 0 have no isometric point. -/
def H2 : Prop :=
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
 ¬ ∃ x : Fin 21 → ℝ, dp x x = 1 ∧ (∀ s, dp (A s *ᵥ x) x = 0) ∧
  ∀ s t, dp (A s *ᵥ x) (A t *ᵥ x) = if s = t then 1 else 0

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 A Q v y z p q g M dy dp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6
  rcases h1 A Q v y z a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 with h | h
  · exact h
  · exact absurd h (h2 A Q v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

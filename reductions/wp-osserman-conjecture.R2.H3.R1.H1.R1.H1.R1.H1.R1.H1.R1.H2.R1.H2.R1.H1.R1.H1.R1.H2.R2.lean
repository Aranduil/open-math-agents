import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-
Split of the block vanishing P0(y) M(z1) Pp(y) = 0 in type (21, 10) into geometry and algebra.
* H1 (geometry): the shape operators A_s belong to a Clifford system. That is, there are vectors
  u_(a,s), skew in (a, s), with A_s u_(a,t) + A_t u_(a,s) = 0 and
  M(w)^2 + sum_a U(a;w) U(a;w)^T = |w|^2 for U(a;w) = sum_s w_s u_(a,s).
  The given v need not be u: v is not unique, because the p_s satisfy a linear syzygy.
* H2 (algebra): for such a Clifford system of ten symmetric matrices on a space of dimension
  32 = 1 + 21 + 10, one unit vector xp in V_+(y) with P0(y) M(z1) xp = 0 forces P0(y) M(z1) Pp(y) = 0.
  No cubic form and no Ozeki-Takeuchi equation occurs in H2.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2

open scoped BigOperators Matrix

/-- The Ozeki-Takeuchi data of type (21, 10) come from a Clifford system: there is a skew
family u with A_s u_(a,t) + A_t u_(a,s) = 0 and M(w)^2 + sum_a U(a;w) U(a;w)^T = |w|^2. -/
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
 ∃ u : Fin 10 → Fin 10 → Fin 21 → ℝ, (∀ a s t, A s *ᵥ u a t + A t *ᵥ u a s = 0) ∧ (∀ a s, u a s = -u s a) ∧
  ∀ w : Fin 10 → ℝ, M w * M w + ∑ a, Matrix.vecMulVec (∑ s, w s • u a s) (∑ s, w s • u a s) =
   dy w w • (1 : Matrix (Fin 21) (Fin 21) ℝ)

/-- For a Clifford system in type (21, 10), one unit vector xp in V_+(y) with P0(y) M(z1) xp = 0
forces the full block P0(y) M(z1) Pp(y) to vanish. -/
def H2 : Prop :=
 ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (v : Fin 10 → Fin 10 → Fin 21 → ℝ)
  (y z1 : Fin 10 → ℝ) (xp : Fin 21 → ℝ),
 let M (y : Fin 10 → ℝ) := ∑ s, y s • A s
 let Pp := (1/2 : ℝ) • (M y * M y + M y)
 let P0 := 1 - M y * M y
 (∀ s, (A s).transpose = A s) → (∀ w, (M w * M w).trace = 12 * ∑ s, w s * w s) →
 (∀ a s t, A s *ᵥ v a t + A t *ᵥ v a s = 0) → (∀ a s, v a s = -v s a) →
 (∀ w : Fin 10 → ℝ, M w * M w + ∑ a, Matrix.vecMulVec (∑ s, w s • v a s) (∑ s, w s • v a s) =
   (∑ s, w s * w s) • (1 : Matrix (Fin 21) (Fin 21) ℝ)) →
 ∑ s, y s * y s = 1 → ∑ s, z1 s * z1 s = 1 → ∑ s, y s * z1 s = 0 → ∑ i, xp i * xp i = 1 →
 Pp *ᵥ xp = xp → P0 *ᵥ (M z1 *ᵥ xp) = 0 → P0 * M z1 * Pp = 0

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 A Q v y z1 xp e
  have h1' := h1 A Q v
  dsimp only at h1' ⊢
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  obtain ⟨u, hAu, hsk, hcl⟩ := h1' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  exact h2 A u y z1 xp a1 a5 hAu hsk hcl b1 b2 b3 b4 b5 b6

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2

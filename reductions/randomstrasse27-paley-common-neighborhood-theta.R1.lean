import OMAStatements.S_randomstrasse27_paley_common_neighborhood_theta
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Symmetric and antisymmetric dual blocks for the reflection x ↦ 1 - x.
-- The two blocks are indexed by one representative of each orbit.

namespace OMA.R_randomstrasse27_paley_common_neighborhood_theta_R1

open OMA.S_randomstrasse27_paley_common_neighborhood_theta Matrix
open scoped Classical

/-- A dual bound allowing an absolute error budget separately at each vertex.
Only errors on edges of G contribute to the budget. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (X D : Matrix V V ℝ),
    IsThetaFeasible Gᶜ X → D.PosSemidef → ∀ s t : ℝ,
      (∀ i, s + D i i + (∑ j, if G.Adj i j then |s + D i j| else 0) ≤ t) →
        s * (∑ i, ∑ j, X i j) ≤ t

/-- Integer features on the reflection orbits. The second feature vector
changes sign across a pair and vanishes at a fixed point. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ hp : p.Prime, p % 4 = 1 →
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Fintype (localVertices p) := Fintype.ofFinite _
    let key := fun i : localVertices p => min i.val.val (1 - i.val).val
    let r := fun i => (⟨key i, i, rfl⟩ : Set.range key)
    let sign := fun i : localVertices p =>
      if i.val = 1 - i.val then (0 : ℤ) else if key i = i.val.val then 1 else -1
    ∃ (s : ℤ) (d e : ℕ) (U : Set.range key → Fin d → ℤ) (W : Set.range key → Fin e → ℤ),
      0 < s ∧
      let K := fun i j =>
        (∑ k, U (r i) k * U (r j) k) + ∑ k, (sign i * W (r i) k) * (sign j * W (r j) k)
      ∀ i, 9 * (s + K i i + (∑ j, if (localization p).Adj i j then |s + K i j| else 0)) ^ 2
        ≤ 4 * (p : ℤ) * s ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_randomstrasse27_paley_common_neighborhood_theta.main := by
  rintro dual ⟨P, family⟩
  refine ⟨P, ?_⟩
  intro p hP hp h4
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fintype (localVertices p) := Fintype.ofFinite _
  let key := fun i : localVertices p => min i.val.val (1 - i.val).val
  let r := fun i => (⟨key i, i, rfl⟩ : Set.range key)
  let sign := fun i : localVertices p =>
    if i.val = 1 - i.val then (0 : ℤ) else if key i = i.val.val then 1 else -1
  obtain ⟨s, d, e, U, W, hs, small⟩ := family p hP hp h4
  let K := fun i j =>
    (∑ k, U (r i) k * U (r j) k) + ∑ k, (sign i * W (r i) k) * (sign j * W (r j) k)
  let D : Matrix (localVertices p) (localVertices p) ℝ := Matrix.of fun i j => (K i j : ℝ)
  let A : Matrix (localVertices p) (Fin d) ℝ := Matrix.of fun i k => (U (r i) k : ℝ)
  let B : Matrix (localVertices p) (Fin e) ℝ :=
    Matrix.of fun i k => ((sign i * W (r i) k : ℤ) : ℝ)
  have gram : D = A * Aᴴ + B * Bᴴ := by
    ext i j
    simp [D, K, A, B, Matrix.mul_apply]
  have psd : D.PosSemidef := by
    rw [gram]
    exact (posSemidef_self_mul_conjTranspose A).add (posSemidef_self_mul_conjTranspose B)
  have pos : (0 : ℝ) < s := by exact_mod_cast hs
  change ∀ X : Matrix (localVertices p) (localVertices p) ℝ, IsThetaFeasible (localization p)ᶜ X →
    ∑ i, ∑ j, X i j ≤ (2 / 3 : ℝ) * Real.sqrt p
  intro X hx
  apply (mul_le_mul_iff_right₀ pos).mp
  apply dual _ (localization p) X D hx psd
  intro i
  let z : ℤ := s + K i i + (∑ j, if (localization p).Adj i j then |s + K i j| else 0)
  have hz : (9 : ℝ) * (z : ℝ) ^ 2 ≤ 4 * (p : ℝ) * (s : ℝ) ^ 2 := by
    exact_mod_cast (show 9 * z ^ 2 ≤ 4 * (p : ℤ) * s ^ 2 from small i)
  have cast : (z : ℝ) = (s : ℝ) + D i i +
      ∑ j, if (localization p).Adj i j then |(s : ℝ) + D i j| else 0 := by
    simp [z, D, apply_ite (Int.cast : ℤ → ℝ)]
  rw [← cast]
  have sq : (z : ℝ) ^ 2 ≤ ((s : ℝ) * (2 / 3 * Real.sqrt p)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith
  exact le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by simpa only [sq_abs] using sq))

end OMA.R_randomstrasse27_paley_common_neighborhood_theta_R1

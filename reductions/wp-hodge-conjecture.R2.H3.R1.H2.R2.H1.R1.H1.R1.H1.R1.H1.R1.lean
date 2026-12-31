import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root problem by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405050
/-!
# One simplex against a finitely additive probability

Replace the simultaneous weighted family by a price on individual
projector columns of fine simplices. Prices multiplicatively dominate
the absolute minors at the requested precision. Against each probability
on the cycle-trivial cochains, find just one simplex whose disagreement
has probability larger than its total price. The simplex can depend on
the probability. No regularity or common finite pool is required.

H2 is a minimax result on arbitrary sets. Finite additivity matters:
for initial segments of the naturals, every countably additive probability
gives some segment positive mass, yet no finite collection covers the
naturals. A free ultrafilter detects the obstruction. The geometric price
and response problem in H1 remains open.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial Module
open scoped Classical
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2*k → j + 1 ≤ n →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y ⊆ X, SmallSupport n (j+1) Y ∧ ∃ a, ChainIn Y a ∧ IsCycle a ∧
    ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a) →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) → φ c ≠ 0 →
  ∃ e m : ℕ, ∃ B : Basis (Fin m) ℂ (homogeneousSubmodule (Fin (n+1)) ℂ e),
    let N := finrank ℂ (homogeneousSubmodule (Fin (j+2)) ℂ e)
    ∀ δ ε : ℝ, 0 < δ → 0 < ε →
    let S := {s : Simplex (2*k) (HSpace n) // ∀ t, s t ∈ X ∧
      dist (s t) (s (_root_.stdSimplex.vertex 0)) < δ}
    let I := {f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ // ∀ a, IsCycle a → f a = 0}
    let V := fun (s : S) (h : Fin (n+1)) (b : Fin m) =>
      eval (fun l => s.val (_root_.stdSimplex.vertex 0) (l,h)) (B b).val
    ∃ P : S → Fin (n+1) → ℝ, (∀ s h, 0 ≤ P s h) ∧
      (∀ (s : Fin N → S) (h : Fin N → Fin (n+1)),
        (∑ y : Fin N → Fin m, ‖(Matrix.of fun i l => V (s i) (h i) (y l)).det‖) ≤
          ε * ∏ i, P (s i) (h i)) ∧
      ∀ (μ : Set I → ℝ), μ Set.univ = 1 → (∀ A, 0 ≤ μ A) →
      (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) →
        ∃ s : S, (∑ h, P s h) < μ {f | f.val (Finsupp.single s.val 1) ≠ φ (Finsupp.single s.val 1)}

def H2 : Prop :=
  ∀ (I S : Type) (A : S → Set I) (p : S → ℝ), (∀ s, 0 ≤ p s) →
    (∀ (μ : Set I → ℝ), μ Set.univ = 1 → (∀ A, 0 ≤ μ A) →
      (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) →
        ∃ s, p s < μ (A s)) →
    ∃ (r : ℕ) (s : Fin r → S) (w : Fin r → ℝ), (∀ i, 0 ≤ w i) ∧
      (∑ i, w i * p (s i)) ≤ 1 ∧
      ∀ f : I, 1 ≤ ∑ i, if f ∈ A (s i) then w i else 0

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro geom dual n d X sx k j hk kj jd jk jn c hc sc zc pc old φ cl nz
  obtain ⟨e,m,B,test⟩ := geom n d X sx k j hk kj jd jk jn c hc sc zc pc old φ cl nz
  let N := finrank ℂ (homogeneousSubmodule (Fin (j+2)) ℂ e)
  refine ⟨e,m,B, fun δ ε hd he => ?_⟩
  let S := {s : Simplex (2*k) (HSpace n) // ∀ t, s t ∈ X ∧
      dist (s t) (s (_root_.stdSimplex.vertex 0)) < δ}
  let I := {f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ // ∀ a, IsCycle a → f a = 0}
  let A := fun s : S => {f : I | f.val (Finsupp.single s.val 1) ≠ φ (Finsupp.single s.val 1)}
  obtain ⟨P,nn,bnd,beat⟩ := test δ (ε/2) hd (half_pos he)
  obtain ⟨r,s,w,nw,budget,hit⟩ := dual I S A (fun s => ∑ h, P s h)
    (fun s => Finset.sum_nonneg fun h _ => nn s h) beat
  refine ⟨r,fun i => (s i).val,w,nw,fun i => (s i).property,?_,?_⟩
  · intro f hf
    apply (hit ⟨f,hf⟩).trans
    apply Finset.sum_le_sum
    intro i _
    by_cases h : f (Finsupp.single (s i).val 1) = φ (Finsupp.single (s i).val 1)
    · simp [A,h]
    · simp [A,h]
  let W := fun u : Fin r × Fin (n+1) => w u.1 * P (s u.1) u.2
  have mass : (∑ u, W u) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simpa only [W, ← Finset.mul_sum] using budget
  have nonneg : 0 ≤ ∑ u, W u :=
    Finset.sum_nonneg fun u _ => mul_nonneg (nw _) (nn _ _)
  have total : (∑ x : Fin N → Fin r × Fin (n+1), ∏ i, W (x i)) ≤ 1 := by
    rw [← Fintype.prod_sum (fun _ : Fin N => W)]
    exact Finset.prod_le_one (fun _ _ => nonneg) (fun _ _ => mass)
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_trans _ (show ε/2 * (∑ x : Fin N → Fin r × Fin (n+1), ∏ i, W (x i)) ≤ ε/2 from
    mul_le_of_le_one_right (half_pos he).le total)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  apply le_trans (mul_le_mul_of_nonneg_left (bnd (fun i => s (x i).1) (fun i => (x i).2))
    (Finset.prod_nonneg (fun i _ => nw (x i).1)))
  simp only [W, Finset.prod_mul_distrib]
  exact le_of_eq (mul_left_comm _ _ _)

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

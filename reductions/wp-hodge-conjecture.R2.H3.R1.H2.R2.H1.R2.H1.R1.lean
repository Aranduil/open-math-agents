import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2
import Mathlib

-- Credit: @drdedge. Parent by @William7743. Statement by @Hennyrick.
/-!
# Passing from empirical concentration to local probes

Each probe must be witnessed on a positive fraction of a common sample.
The fraction may depend on the list and scale. On each projection only
a vanishing fraction of ordered r-tuples may have a large determinant.
H2 selects witnesses simultaneously by a finite counting argument.
The density bound must precede L to prevent dilution with irrelevant points.
H1 still contains the geometric support problem.
-/
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1
open OMA.S_wp_hodge_conjecture Metric Set
open scoped Classical

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k → j + 1 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) → φ c ≠ 0 →
  ∃ (e r : ℕ) (p : Fin r → MvPolynomial (Fin (j+2)) ℂ), 0 < r ∧
    LinearIndependent ℂ p ∧ (∀ i, (p i).IsHomogeneous e) ∧
    ∀ G : Finset {g : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ //
      ∀ a, IsCycle a → g a = 0},
    ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, 0 < D ∧
    ∀ L : ℕ, ∃ (N : ℕ) (z : Fin N → Fin (n+1) → ℂ) (S : ↥G → Finset (Fin N)),
      0 < N ∧ (∀ g, N ≤ D * (S g).card) ∧
      (∀ g, ∀ b ∈ S g, ‖z b‖ = 1 ∧
        ∃ s : Simplex (2*k) (HSpace n),
          s (_root_.stdSimplex.vertex 0) = projPt (z b) ∧
          (∀ t, s t ∈ X ∧ dist (s t) (projPt (z b)) < δ) ∧
          φ (Finsupp.single s 1) ≠ g.val.val (Finsupp.single s 1)) ∧
      ∀ u : Fin (j+2) ↪ Fin (n+1),
        (Finset.univ.filter (fun b : Fin r → Fin N =>
          δ ≤ ‖(Matrix.of fun i l => MvPolynomial.eval (z (b i) ∘ u) (p l)).det‖)).card * L < N^r

def H2 : Prop :=
  ∀ (G U : Type) [Fintype G] [Fintype U] (N D r : ℕ), 0 < N →
  ∀ (S : G → Finset (Fin N)), (∀ g, N ≤ D * (S g).card) →
  ∀ B : U → Finset (Fin r → Fin N),
    (∀ u, (B u).card * (D ^ Fintype.card G * (Fintype.card (U × (Fin r → G)) + 1)) < N^r) →
    ∃ f : G → Fin N, (∀ g, f g ∈ S g) ∧
      ∀ (u : U) (a : Fin r → G), Function.Injective a → f ∘ a ∉ B u

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2.H1 := by
  intro h1 h2 n d X hX k j hk hj hd hjk hn c hc hs hy ho hY φ hφ hnz
  obtain ⟨e, r, p, hr, hi, hp, samples⟩ :=
    h1 n d X hX k j hk hj hd hjk hn c hc hs hy ho hY φ hφ hnz
  refine ⟨e, r, p, hr, hi, hp, ?_⟩
  intro G δ hδ
  let U := Fin (j+2) ↪ Fin (n+1)
  obtain ⟨D, _, cloud⟩ := samples G δ hδ
  obtain ⟨N, z, S, hN, density, witness, rare⟩ :=
    cloud (D ^ Fintype.card ↥G * (Fintype.card (U × (Fin r → ↥G)) + 1))
  let B : U → Finset (Fin r → Fin N) := fun u =>
    Finset.univ.filter (fun b : Fin r → Fin N =>
      δ ≤ ‖(Matrix.of fun i l => MvPolynomial.eval (z (b i) ∘ u) (p l)).det‖)
  obtain ⟨f, hf, avoid⟩ := h2 ↥G U N D r hN S density B rare
  refine ⟨z ∘ f, fun g => witness g (f g) (hf g), ?_⟩
  intro u a
  by_cases ha : Function.Injective a
  · exact lt_of_not_ge fun bad => avoid u a ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩)
  · unfold Function.Injective at ha
    push Not at ha
    obtain ⟨i, l, he, hne⟩ := ha
    rw [Matrix.det_zero_of_row_eq hne (by funext b; simp only [Matrix.of_apply, he]), norm_zero]
    exact hδ

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1

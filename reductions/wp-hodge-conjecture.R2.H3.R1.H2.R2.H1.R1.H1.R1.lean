import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1
import Mathlib.LinearAlgebra.Dual.Lemmas

-- Credit: @drdedge
/-!
# Local cochain obstruction and singular approximation

Under @William7743's finite dictionary criterion (#395186), first
select small simplices where the measured cochain disagrees with
every functional trivial on cycles. No boundary cancellations or
chain coefficients are prescribed. Require each sampled evaluation
matrix to admit a nearby singular matrix. Its kernel may vary with
every sample. The degree stays fixed as the dictionary and mesh vary.

H2 is separation on the span of the allowed simplices. H3 measures
how far singular matrices must stay from a neighborhood of the
identity. The two margins sum to less than 1/N for positive N.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial Module
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1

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
  ∃ e : ℕ, let N := finrank ℂ (homogeneousSubmodule (Fin (j+2)) ℂ e)
    ∀ δ : ℝ, 0 < δ → ∀ Q : Finset (MvPolynomial (Fin (n+1)) ℂ),
    ∃ S : Set (Simplex (2*k) (HSpace n)),
      (∀ s ∈ S, ∀ t, s t ∈ X ∧ dist (s t) (s (_root_.stdSimplex.vertex 0)) < δ) ∧
      (∀ f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ a, IsCycle a → f a = 0) →
        ∃ s ∈ S, f (Finsupp.single s 1) ≠ φ (Finsupp.single s 1)) ∧
      ∀ (s : Fin N → Simplex (2*k) (HSpace n)), (∀ i, s i ∈ S) →
      ∀ (b : Fin N → Fin (n+1)) (p : Fin N → MvPolynomial (Fin (n+1)) ℂ),
        (∀ l, p l ∈ Q ∧ (p l).IsHomogeneous e) →
        ∃ (M : Fin N → Fin N → ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
          (∀ i, ∑ l, M i l * u l = 0) ∧
          ∀ i l, dist (M i l)
            (eval (fun r => s i (_root_.stdSimplex.vertex 0) (r,b i)) (p l)) ≤
              1 / ((N:ℝ)+1)^2

def H2 : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (q : ℕ) (S : Set (Simplex q E))
    (φ : Chain q E →ₗ[ℚ] ℚ),
    (∀ f : Chain q E →ₗ[ℚ] ℚ, (∀ a, IsCycle a → f a = 0) →
      ∃ s ∈ S, f (Finsupp.single s 1) ≠ φ (Finsupp.single s 1)) →
    ∃ a : Chain q E, (∀ s ∈ a.support, s ∈ S) ∧ IsCycle a ∧ φ a ≠ 0

def H3 : Prop :=
  ∀ (N : ℕ) (M D : Fin N → Fin N → ℂ),
    (∃ u : Fin N → ℂ, u ≠ 0 ∧ ∀ i, ∑ l, M i l * u l = 0) →
    (∀ i l, dist (M i l) (D i l) ≤ 1 / ((N:ℝ)+1)^2) →
    ∃ i l, 1 / ((N:ℝ)+1) ≤ dist (D i l) (if i = l then (1:ℂ) else 0)

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1.H1 := by
  intro sample separate gap n d X sx k j hk kj jd jk jn c hc sc zc pc supp φ cl nz
  obtain ⟨e,test⟩ := sample n d X sx k j hk kj jd jk jn c hc sc zc pc supp φ cl nz
  refine ⟨e,?_⟩
  intro N δ pos Q
  obtain ⟨S,small,obstruction,approx⟩ := test δ pos Q
  obtain ⟨a,ha,za,na⟩ := separate _ _ S φ obstruction
  refine ⟨a,fun s hs t => (small s (ha s (Finsupp.mem_support_iff.mpr hs)) t).1,
    za,na,fun s hs t => (small s (ha s hs) t).2,?_⟩
  intro x hx b p hp
  choose s hs eq using hx
  obtain ⟨M,u,nu,ker,err⟩ := approx s (fun i => ha _ (hs i)) b p hp
  refine gap N M (fun i l => eval (fun r => x i (r,b i)) (p l)) ⟨u,nu,ker⟩ ?_
  intro i l
  rw [eq i]
  exact err i l

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1

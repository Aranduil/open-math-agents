import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root problem by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410347
/-!
A countable family of exceptional loci for each reading suffices.
The relation may change with the point, with no degree bound or common
finite-dimensional space. Only a nonmeagre set of points must be covered.
The dense set on which one can join points by analytic arcs need not
contain the boundary. H2 propagates one local identity to the full lift.
Constructing a detected simplex with this regularity remains open.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial
open scoped Classical
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 ≤ k → k + 2 ≤ d → k + 2 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (¬ ∃ (Y₀ : Set (HSpace n)), Y₀ ⊆ X ∧ ProjAlg n Y₀ ∧
    ∃ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous e ∧
      (∃ L' : Fin (k + 2) → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
          MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (k + 2), (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) ∧
      ∃ a : Chain (2 * k) (HSpace n),
        ChainIn (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
          MvPolynomial.eval w f = 0}) a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 2) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 →
    (∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → L (boundary (2*k) b) = 0) →
    ∀ ψ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ a, IsCycle a → ψ a = L a) →
    ∃ s : Simplex (2*k) (HSpace n),
      ψ (Finsupp.single s 1) ≠ 0 ∧ (∀ t, s t ∈ X) ∧
      ∃ z : BarySimplex (2*k) → Fin (n+1) → ℂ,
        (∀ t, z t ≠ 0 ∧ projPt (z t) = s t) ∧
        (∀ i, Continuous (fun t => z t i)) ∧
        (∃ D : Set (BarySimplex (2*k)), Dense D ∧ ∀ x ∈ D, ∀ y ∈ D,
          ∃ γ : ℝ → BarySimplex (2*k), Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
            ∀ i, AnalyticOnNhd ℝ (fun u => z (γ u) i) Set.univ) ∧
        ∀ g : MvPolynomial (Fin (k+2)) ℂ →ₐ[ℂ]
            Algebra.adjoin ℂ (Set.range (fun i t => z t i)),
          ∃ p : ℕ → MvPolynomial (Fin (k+2)) ℂ, (∀ j, p j ≠ 0) ∧
            ¬ IsMeagre {t | ∃ j, (g (p j)).val t = 0}

def H2 : Prop :=
  ∀ (T : Type) [TopologicalSpace T] (m : ℕ) (z : T → Fin m → ℂ),
    (∀ i, Continuous (fun t => z t i)) →
    (∃ D : Set T, Dense D ∧ ∀ x ∈ D, ∀ y ∈ D,
      ∃ γ : ℝ → T, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ i, AnalyticOnNhd ℝ (fun u => z (γ u) i) Set.univ) →
    ∀ F : ℕ → T → ℂ, (∀ j, F j ∈ Algebra.adjoin ℂ (Set.range (fun i t => z t i))) →
    (¬ IsMeagre {t | ∃ j, F j t = 0}) → ∃ j, ∀ t, F j t = 0

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro geom propagate n d X hX k hk hd hn c hc hs hz hp hno hsmall L hL hb ψ hψ
  obtain ⟨s, hdet, hin, z, hlift, cont, arcs, cover⟩ :=
    geom n d X hX k hk hd hn c hc hs hz hp hno hsmall L hL hb ψ hψ
  refine ⟨s, hdet, hin, z, hlift, fun g => ?_⟩
  obtain ⟨p, pn, big⟩ := cover g
  obtain ⟨j, zero⟩ := propagate _ _ z cont arcs (fun j => (g (p j)).val)
    (fun j => (g (p j)).property) big
  let V := Submodule.span ℂ ({p j} : Set (MvPolynomial (Fin (k+2)) ℂ))
  let N := Module.finrank ℂ V
  let q : V := ⟨p j, Submodule.mem_span_singleton_self _⟩
  have nq : q ≠ 0 := fun h => pn j (congrArg Subtype.val h)
  exact ⟨V, Module.Finite.span_singleton ℂ _, N, fun u =>
    ⟨Finset.range N, Finset.Subset.refl _, (Finset.card_range N).ge,
      q, nq, fun l _ => zero (u l)⟩⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root problem by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405689
/-!
# Sparse incidence panels for the final support drop

H1 is the open geometric step. Test k+2 polynomial readings of the
lift, encoded by the images of the variables under g. The simplex
and its lift must work for every such test. For a given test choose
a finite-dimensional polynomial space V and a panel size N. In each
panel, just dim V entries must lie on a common nonzero polynomial
from V. Both the entries and the polynomial may depend on the panel.
There is no lower bound on the fraction dim V / N.

This threshold is sharp for a fixed V. Any dim V - 1 evaluations
automatically have common nontrivial kernel. For example, on affine
space with all affine linear polynomials, that weaker test succeeds
even for the identity projection. With the stated threshold, H2
builds arbitrarily large panels in general position whenever the
readings have no polynomial relation. Conversely, one relation
already gives a one-dimensional test space. No irreducibility of
the image or regularity of the lifts is assumed.

H3 uses Noether normalization of the entire coordinate algebra to
replace the separate tests by k+1 simultaneous parameters. We get
global monic relations, so a single feature per coordinate suffices
in the parent. This does not construct the detected simplex.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial
open scoped Classical
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1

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
        ∀ g : MvPolynomial (Fin (k+2)) ℂ →ₐ[ℂ]
            Algebra.adjoin ℂ (Set.range (fun i t => z t i)),
          ∃ (V : Submodule ℂ (MvPolynomial (Fin (k+2)) ℂ)) (_ : Module.Finite ℂ V)
            (N : ℕ), ∀ u : ℕ → BarySimplex (2*k),
            ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ Module.finrank ℂ V ≤ S.card ∧
              ∃ p : V, p ≠ 0 ∧ ∀ j ∈ S, (g p.val).val (u j) = 0

def H2 : Prop :=
  ∀ (T : Type) [Nonempty T] (r : ℕ)
    (g : MvPolynomial (Fin r) ℂ →ₐ[ℂ] (T → ℂ)), Function.Injective g →
    ∀ (V : Submodule ℂ (MvPolynomial (Fin r) ℂ)) [Module.Finite ℂ V]
      (N : ℕ), ∃ u : ℕ → T, ∀ S : Finset ℕ, S ⊆ Finset.range N →
        Module.finrank ℂ V ≤ S.card → ∀ p : V, p ≠ 0 → ∃ j ∈ S, g p.val (u j) ≠ 0

def H3 : Prop :=
  ∀ (T : Type) [Nonempty T] (n k : ℕ) (z : T → Fin (n+1) → ℂ),
    (∀ g : MvPolynomial (Fin (k+2)) ℂ →ₐ[ℂ]
      Algebra.adjoin ℂ (Set.range (fun i t => z t i)), ¬ Function.Injective g) →
    ∃ y : T → Fin (k+1) → ℂ,
      ∀ i, ∃ (e : ℕ) (P : Fin e → MvPolynomial (Fin (k+1)) ℂ),
        ∀ t, (∑ j : Fin e, eval (y t) (P j) * z t i ^ j.val) = z t i ^ e

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro geom sample normalize n d X hX k hk hd hn c hc hs hz hp hno hsmall L hL hb ψ hψ
  obtain ⟨s, hdet, hin, z, hlift, hit⟩ :=
    geom n d X hX k hk hd hn c hc hs hz hp hno hsmall L hL hb ψ hψ
  let : Nonempty (BarySimplex (2*k)) := ⟨_root_.stdSimplex.vertex 0⟩
  have bound : ∀ g : MvPolynomial (Fin (k+2)) ℂ →ₐ[ℂ]
      Algebra.adjoin ℂ (Set.range (fun i t => z t i)), ¬ Function.Injective g := by
    intro g hg
    obtain ⟨V, hV, N, bad⟩ := hit g
    let A := Algebra.adjoin ℂ (Set.range (fun i t => z t i))
    obtain ⟨u, good⟩ := sample _ _ (A.val.comp g) (Subtype.val_injective.comp hg) V N
    obtain ⟨S, hS, hcS, p, hne, van⟩ := bad u
    obtain ⟨j, hj, hnj⟩ := good S hS hcS p hne
    exact hnj (van j hj)
  obtain ⟨y, rel⟩ := normalize _ n k z bound
  refine ⟨s, hdet, hin, z, y, hlift, fun i => ?_⟩
  obtain ⟨e, P, eqn⟩ := rel i
  refine ⟨e, 1, fun _ => P, fun _ _ => ⟨fun _ => 1, fun t _ => ?_⟩⟩
  simp [eqn t]

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1

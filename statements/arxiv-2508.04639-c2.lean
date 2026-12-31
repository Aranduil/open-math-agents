-- corrects: arxiv-2508.04639
import Mathlib

/-!
# The Wronski orthogonalization process in Hilbert function spaces

Conjecture 8 of Athanasios Christou Micheas, The Wronski orthogonalization process
in Hilbert function spaces (https://arxiv.org/abs/2508.04639).

The parent statement arxiv-2508.04639 was flagged on 2026-12-01 because its merged
disproof used the 2-dimensional basis 1 and x^2 + 1, whose Wronskian 2x vanishes at 0.

This corrected edition preserves all five parent definitions verbatim (Regular, Solves,
Fundamental, SameEquation, basisOrder), preserves parent submitter credit, and adds
the paper's analyticity, continuous point-evaluation, nonvanishing initial vector,
and nonvanishing Wronskian hypotheses (Section 2 and Wronski basis conditions 1 and 2):
1. Nonempty ι, and some basis function has no zeros on K.
2. Every function in the Hilbert space is globally analytic on K (hence C^infty and
   Borel measurable), and point evaluation v |-> embed v x is continuous for each x.
3. Finite case: every enumeration of the finite basis has nowhere-vanishing Wronskian
   on K (ruling out the parent 1, x^2 + 1 counterexample).
4. Countably infinite case: there exists an enumeration e : Nat ≃ ι whose first
   element is nowhere zero and whose finite initial Wronskians W(e_0, ..., e_{m-1})
   are nowhere zero on K for every m > 0.

Even under all of these strengthened hypotheses, Conjecture 8 remains false in the
explicitly stated countably infinite case: in the Segal-Bargmann (Fock) Hilbert space
on C (isometrically represented by ell^2(Nat, C) with embed c z = sum c_n z^n / sqrt(n!)),
all hypotheses hold with constant nonzero Wronskians W(e_0, ..., e_{m-1})(z) = prod sqrt(k!),
yet no regular infinite-order HODE can annihilate every basis function at z = 0.

Source: https://arxiv.org/abs/2508.04639
Parent: statements/arxiv-2508.04639.lean (submitted by @marcusbuffett, codex / gpt-6.2-sol).
Credit: @yhay81
-/

namespace OMA.S_arxiv_2508_04639_c2

/-- The coefficients of a homogeneous linear ODE over the real or complex field.
A finite order equation is normalized to have leading coefficient one as in
Remark 1. For infinite order the differential expression is a convergent series. -/
def Regular {K : Type} [RCLike K] (order : Option ℕ) (a : ℕ → K → K) : Prop :=
  match order with
  | some n => (∀ j, Continuous (a j)) ∧ (∀ x, a n x = 1) ∧
      (∀ j, n < j → a j = 0)
  | none => ∀ x, ∃ j, a j x ≠ 0

/-- The classical solutions of the normalized differential equation. -/
def Solves {K : Type} [RCLike K] (order : Option ℕ) (a : ℕ → K → K) (y : K → K) :
    Prop :=
  match order with
  | some n => ContDiff K n y ∧ ∀ x,
      ∑ j ∈ Finset.range (n + 1), a j x * iteratedDeriv j y x = 0
  | none => AnalyticOnNhd K y Set.univ ∧
      ∀ x, HasSum (fun j => a j x * iteratedDeriv j y x) 0

/-- A fundamental family consists of solutions and spans all solutions. In the
infinite case the span is the closed span in the given Hilbert function space. -/
def Fundamental {K H ι : Type} [RCLike K] [NormedAddCommGroup H] [InnerProductSpace K H]
    (embed : H →ₗ[K] (K → K)) (E : ι → H) (order : Option ℕ) (a : ℕ → K → K) : Prop :=
  (∀ i, Solves order a (embed (E i))) ∧
    ∀ y, Solves order a y →
      match order with
      | some _ => y ∈ Submodule.span K (Set.range (fun i => embed (E i)))
      | none => y ∈ Set.range embed

/-- Equations differing by a pointwise nonzero scalar factor are the same equation.
The normalization makes this equality of coefficient families in finite order. -/
def SameEquation {K : Type} [RCLike K] (a b : ℕ → K → K) : Prop :=
  ∀ x, ∃ c : K, c ≠ 0 ∧ ∀ j, b j x = c * a j x

noncomputable def basisOrder (ι : Type) : Option ℕ := by
  classical
  exact if Finite ι then some (Nat.card ι) else none

/-- Wronskian determinant of a finite tuple of functions at `x`. -/
noncomputable def wronskian {K : Type} [RCLike K] {m : ℕ} (f : Fin m → K → K) (x : K) : K :=
  (Matrix.of fun i j : Fin m => iteratedDeriv i.val (f j) x).det

/-- Strengthened Conjecture 8: analytic Hilbert function space with continuous point
evaluations, nowhere-vanishing initial basis function, and nowhere-vanishing Wronskians
in both the finite and countably infinite cases. -/
theorem main :
    ∀ (K : Type) [RCLike K] (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace K H] [CompleteSpace H] (ι : Type) [Nonempty ι]
      (embed : H →ₗ[K] (K → K)) (E : ι → H),
      Function.Injective embed →
      (∀ v, @Measurable K K (borel K) (borel K) (embed v)) →
      (∀ v, AnalyticOnNhd K (embed v) Set.univ) →
      (∀ x : K, Continuous (fun v : H => embed v x)) →
      Orthonormal K E →
      (Submodule.span K (Set.range E)).topologicalClosure = ⊤ →
      (∃ i₀ : ι, ∀ x : K, embed (E i₀) x ≠ 0) →
      (Finite ι → ∀ (e : Fin (Nat.card ι) ≃ ι) (x : K),
        wronskian (fun j => embed (E (e j))) x ≠ 0) →
      (Infinite ι → Countable ι → ∃ e : ℕ ≃ ι,
        (∀ x : K, embed (E (e 0)) x ≠ 0) ∧
        ∀ m : ℕ, 0 < m → ∀ x : K,
          wronskian (fun j : Fin m => embed (E (e j.val))) x ≠ 0) →
      let order := basisOrder ι
      ∃ a : ℕ → K → K, Regular order a ∧ Fundamental embed E order a ∧
        ∀ b : ℕ → K → K, Regular order b → Fundamental embed E order b → SameEquation a b := by
  sorry

end OMA.S_arxiv_2508_04639_c2

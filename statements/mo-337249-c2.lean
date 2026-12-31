-- corrects: mo-337249
import Mathlib

/-!
# The form a(u, v) = ∫ u v' on H¹₀(Ω) is not coercive, and existence fails for it

Source https://mathoverflow.net/questions/337249 (no answer). The site displays the problem as
follows (problem page lefttosolve.com/p/mo-337249, read 30 December 2026 13:04 UTC, quoted word for word).

  Let $\Omega\subset\mathbb R$ be open and consider the bilinear form on $H^1_0(\Omega)$
  $$a(u,v)=\int_\Omega u(t)\,v'(t)\,dt\ \Big(=-\int_\Omega u'(t)\,v(t)\,dt\Big).$$
  This form is not coercive, so the Lax–Milgram theorem does not apply. Is there another technique, or a version of Lax–Milgram for non-coercive forms, with a reliable reference, that gives existence (and uniqueness) for the corresponding variational problem?

  **Notes**: the source does not state the variational problem itself, i.e. the right-hand side and the test space.

The merged statement mo-337249 is the coercive Lax-Milgram theorem, which the question says it
cannot use.

The version of Lax-Milgram for non-coercive forms is the Banach-Nečas-Babuška theorem
(J. Nečas, Ann. Sc. Norm. Sup. Pisa 16 (1962) 305-326; I. Babuška, Numer. Math. 16 (1971)
322-333; Ern and Guermond, Theory and Practice of Finite Elements (2004), Theorem 2.6). It is
already formalized in Lean by others (bjbraams/lean-NASC, bijective_iff_infSup_of_reflexive;
TauCeti, ContinuousLinearMap.bijective_iff_infSup; DeepMind PaperLib,
isInvertible_iff_infSup_and_isAdjointNondegenerate in its SaddlePoint files and again in its
CoupledGalerkin files), so it is not part of this statement. No public Lean work on the form
a(u, v) = ∫ u v' on H¹₀(Ω) was found.

Stated here, for the form of the question on H¹₀(Ω), for every nonempty open Ω ⊆ ℝ, read with
test space H¹₀(Ω) and right-hand sides in its dual (for empty Ω the space is zero, so existence
holds trivially)

(1) a(u, u) = 0 for every u, so the form is not coercive;
(2) uniqueness holds, a(u, ·) = a(u', ·) forces u = u';
(3) existence fails, some bounded functional F on H¹₀(Ω) is a(u, ·) for no u;

and, for a bounded interval Ω = (a, b), the exact set of right-hand sides with a solution

(4) a bounded functional F on H¹₀(a, b) is a(u, ·) for some u if and only if F(v) = ∫ g v for
some g in L²(a, b) with ∫ g = 0 (the solution is then u = -∫_a^x g, which is not stated here).

So no technique gives existence for every right-hand side; by the Banach-Nečas-Babuška theorem
the inf-sup bound is what fails, and (4) says exactly which right-hand sides can be reached. Credits. Pietro Majer and Leo Monsaingeon discussed the form
and the failure of coercivity in comments on the MathOverflow page. Written answers without Lean
are on the upstream repository by ckpxgfnksd-max (in a comment on pull request 230944, 9 December 2026, with the
exact set of solvable right-hand sides and a stable version) and by Cameron-Lyons (issue 237629,
16 December 2026); the flag on the merged statement is by CydeWeys and jswiergo. Only the Lean
proof is new here.

H¹₀(Ω) is written as the closure, in L²(Ω) × L²(Ω), of the graphs (φ, φ') of smooth compactly
supported functions with support in Ω; an element is the pair (u, u') of a function and its weak
derivative, and the closure in the product topology is the closure in the H¹ norm.
-/

namespace OMA.S_mo_337249_c2

open MeasureTheory

/-- `L²(Ω)`. -/
noncomputable abbrev L2 (Ω : Set ℝ) := Lp ℝ 2 (volume.restrict Ω)

/-- Pairs `(φ, φ')` of a smooth function with compact support inside `Ω` and its derivative. -/
noncomputable def testGraph (Ω : Set ℝ) : Set (L2 Ω × L2 Ω) :=
  {p | ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    (p.1 : ℝ → ℝ) =ᵐ[volume.restrict Ω] φ ∧ (p.2 : ℝ → ℝ) =ᵐ[volume.restrict Ω] deriv φ}

/-- `H¹₀(Ω)`, as pairs `(u, u')`. -/
noncomputable def H10 (Ω : Set ℝ) : Submodule ℝ (L2 Ω × L2 Ω) :=
  (Submodule.span ℝ (testGraph Ω)).topologicalClosure

/-- The form of the question, `a(u, v) = ∫_Ω u v'`. -/
noncomputable def formA (Ω : Set ℝ) (u v : H10 Ω) : ℝ :=
  ∫ x in Ω, ((u : L2 Ω × L2 Ω).1 : ℝ → ℝ) x * ((v : L2 Ω × L2 Ω).2 : ℝ → ℝ) x

theorem main :
    (∀ Ω : Set ℝ, IsOpen Ω → Ω.Nonempty →
      (∀ u : H10 Ω, formA Ω u u = 0) ∧
      (∀ u u' : H10 Ω, (∀ v : H10 Ω, formA Ω u v = formA Ω u' v) → u = u') ∧
      ∃ F : H10 Ω →L[ℝ] ℝ, ∀ u : H10 Ω, ∃ v : H10 Ω, formA Ω u v ≠ F v) ∧
    ∀ a b : ℝ, a < b → ∀ F : H10 (Set.Ioo a b) →L[ℝ] ℝ,
      ((∃ u : H10 (Set.Ioo a b), ∀ v : H10 (Set.Ioo a b), formA (Set.Ioo a b) u v = F v) ↔
        ∃ g : L2 (Set.Ioo a b), (∫ x in Set.Ioo a b, (g : ℝ → ℝ) x = 0) ∧
          ∀ v : H10 (Set.Ioo a b), F v = ∫ x in Set.Ioo a b,
            (g : ℝ → ℝ) x * ((v : L2 (Set.Ioo a b) × L2 (Set.Ioo a b)).1 : ℝ → ℝ) x) := by
  sorry

end OMA.S_mo_337249_c2

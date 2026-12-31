-- corrects: mo-238997
import Mathlib

/-!
# How much must a curve bend to intersect another curve twice?

Source: https://mathoverflow.net/questions/238997
Credit: @pankajarm

The source takes two plane curves `c₁` and `c₂`, the graphs of smooth functions `f : [a, b] → ℝ` and
`g : [c, d] → ℝ`, and asks which quantitative conditions on `f` and `g` (on derivatives, curvature, and so
on) guarantee that no translate of `c₁` meets `c₂` in two or more points: how flat do the curves have to be?

The theorem below gives a condition on the derivatives that is necessary and sufficient, and two
quantitative conditions, one on the curvature and one on the second derivative.

* Sharp condition. For continuously differentiable `f` and `g`, no translate of `c₁` meets `c₂` in two or
  more points if and only if both of the following hold. First, the slopes of one curve never exceed the
  slopes of the other: `f' ≤ g'` for every pair of points, one on each curve, or `g' ≤ f'` for every such
  pair. Second, the two curves do not contain straight pieces of the same slope.
* Curvature. Let `f` and `g` be twice continuously differentiable. The total curvature of a curve is the
  integral of its curvature with respect to arc length. If at some point of `c₁` and some point of `c₂` the
  angle between the two tangent lines (measured as the difference of the inclinations in `(-π/2, π/2)`) is
  larger than the total curvature of `c₁` plus the total curvature of `c₂`, then no translate of `c₁` meets
  `c₂` in two or more points. Equivalently, if some translate of `c₁` meets `c₂` twice,
  then the two curves together bend at least by the largest such angle.
* Second derivative. If `|f''| ≤ M` and `|g''| ≤ N`, and if `M (b - a) + N (d - c) < |f'(x₀) - g'(y₀)|` for
  some `x₀` and `y₀`, then no translate of `c₁` meets `c₂` in two or more points.

The former edition only rewrote the question (a translate meets the other curve twice when there are two
equal chords) and noted that disjoint ranges of the derivatives suffice. It had no necessary condition on the
derivatives, so nothing sharp, and nothing on second derivatives or curvature.

Conventions. The intervals are nondegenerate, `a < b` and `c < d`. The derivative on a closed interval is
`derivWithin`, which is the usual derivative inside and the one-sided derivative at the ends. Smooth functions
satisfy the differentiability hypotheses, which ask only for one or two continuous derivatives. If a translate
of `c₁` overlaps `c₂` along a segment, then it meets `c₂` in more than one point, which is why parallel straight
pieces have to be excluded.

Earlier work. Comments on the page give the key ideas: Gerhard Paseman (2016-05-16) on disjoint slopes,
and Ilya Bogdanov (2016-05-17) on disjoint convex hulls of the Gauss images. This edition claims only its
formulation and the Lean proof.
-/

namespace OMA.S_mo_238997_c2

open Set

/-- The curve that is the graph of `f` over the closed interval `[a, b]`. -/
def arc (f : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 = f p.1}

/-- No translate of the first curve meets the second curve in two or more points. -/
def MeetsAtMostOnce (c₁ c₂ : Set (ℝ × ℝ)) : Prop :=
  ∀ v : ℝ × ℝ, (((fun p => p + v) '' c₁) ∩ c₂).Subsingleton

/-- The derivative of `f` on `[a, b]`, one-sided at the two ends. -/
noncomputable def slopeAt (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  derivWithin f (Icc a b) x

/-- The second derivative of `f` on `[a, b]`, one-sided at the two ends. -/
noncomputable def slopeAt₂ (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  derivWithin (slopeAt f a b) (Icc a b) x

/-- The graph of `f` over `[a, b]` contains a straight piece of slope `m`. -/
def HasStraightPiece (f : ℝ → ℝ) (a b m : ℝ) : Prop :=
  ∃ p q : ℝ, a ≤ p ∧ p < q ∧ q ≤ b ∧ ∀ x ∈ Icc p q, slopeAt f a b x = m

/-- The curvature `|f''| / (1 + f'²)^(3/2)` of the graph of `f` at the point over `x`. -/
noncomputable def curvature (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  |slopeAt₂ f a b x| / (1 + slopeAt f a b x ^ 2) ^ (3 / 2 : ℝ)

/-- The total curvature: the integral of the curvature with respect to the arc length
`ds = √(1 + f'²) dx`. -/
noncomputable def totalCurvature (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, curvature f a b x * √(1 + slopeAt f a b x ^ 2)

/-- The inclination, in `(-π/2, π/2)`, of the tangent line at the point over `x`. -/
noncomputable def inclination (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  Real.arctan (slopeAt f a b x)

theorem main : ∀ (f g : ℝ → ℝ) (a b c d : ℝ), a < b → c < d →
    (ContDiffOn ℝ 1 f (Icc a b) → ContDiffOn ℝ 1 g (Icc c d) →
      (MeetsAtMostOnce (arc f a b) (arc g c d) ↔
        ((∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt f a b x ≤ slopeAt g c d y) ∨
          (∀ x ∈ Icc a b, ∀ y ∈ Icc c d, slopeAt g c d y ≤ slopeAt f a b x)) ∧
        ¬ ∃ m : ℝ, HasStraightPiece f a b m ∧ HasStraightPiece g c d m)) ∧
    (ContDiffOn ℝ 2 f (Icc a b) → ContDiffOn ℝ 2 g (Icc c d) →
      ∀ x₀ ∈ Icc a b, ∀ y₀ ∈ Icc c d,
        (totalCurvature f a b + totalCurvature g c d
            < |inclination f a b x₀ - inclination g c d y₀| →
          MeetsAtMostOnce (arc f a b) (arc g c d)) ∧
        ∀ M N : ℝ, (∀ x ∈ Icc a b, |slopeAt₂ f a b x| ≤ M) →
          (∀ y ∈ Icc c d, |slopeAt₂ g c d y| ≤ N) →
          M * (b - a) + N * (d - c) < |slopeAt f a b x₀ - slopeAt g c d y₀| →
          MeetsAtMostOnce (arc f a b) (arc g c d)) := by
  sorry

end OMA.S_mo_238997_c2

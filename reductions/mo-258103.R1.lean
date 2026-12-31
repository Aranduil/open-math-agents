import OMAStatements.S_mo_258103

/-!
Credit: @bigdegenenergy

Use a compact subset of the ball meeting every orbit as the cocompactness
criterion. This is equivalent to compactness of the quotient: the image of
such a set is the whole quotient, and conversely the images of relatively
compact open neighborhoods cover a compact quotient and admit a finite
subcover. The union of the corresponding closures meets every orbit.
-/

namespace OMA.R_mo_258103_R1

open Set
open scoped Manifold ContDiff
open OMA.S_mo_258103 (E Ball FreeDiscreteHolomorphic DivergenceType EmbedsQuotient TautIn)

/- In the cocompact case the quotient itself is the ambient manifold, with
complex dimension n. The free properly discontinuous holomorphic action
makes the quotient projection a holomorphic covering. Lift each disc to the
ball, choosing its value at zero in the compact orbit transversal. Montel
applied to the finitely many coordinates yields a locally uniform limit into
the closed ball, whose value at zero is still in the transversal. If the
limit attained a unit vector, pairing with that vector would give a scalar
holomorphic function attaining modulus one in the disc, contradicting the
strict norm bound at zero by the maximum modulus principle. Thus the limit
is ball-valued. Projecting it gives the required holomorphic limit; on each
compact subset the lift images along the convergent subsequence eventually
lie in a smaller closed ball, on which the projection is uniformly continuous.
This argument needs no divergence assumption. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ Γ : Subgroup (Equiv.Perm (Ball n)),
    FreeDiscreteHolomorphic Γ →
    (∃ K : Set (Ball n), IsCompact K ∧ ∀ z : Ball n, ∃ g : Γ, g.val z ∈ K) →
    ∃ (N : Type) (_ : MetricSpace N) (_ : SecondCountableTopology N)
      (_ : ChartedSpace (E n) N) (_ : IsManifold 𝓘(ℂ, E n) ∞ N)
      (F : E n → N), IsCompact (univ : Set N) ∧ F '' Metric.ball 0 1 = univ ∧
        EmbedsQuotient (m := n) Γ F ∧ TautIn (m := n) (univ : Set N)

-- The complementary case requires a possibly larger ambient manifold.
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ Γ : Subgroup (Equiv.Perm (Ball n)),
    FreeDiscreteHolomorphic Γ → DivergenceType Γ →
    (¬ ∃ K : Set (Ball n), IsCompact K ∧ ∀ z : Ball n, ∃ g : Γ, g.val z ∈ K) →
    ∃ (m : ℕ) (N : Type) (_ : MetricSpace N) (_ : SecondCountableTopology N)
      (_ : ChartedSpace (E m) N) (_ : IsManifold 𝓘(ℂ, E m) ∞ N)
      (F : E n → N), EmbedsQuotient (m := m) Γ F ∧ TautIn (m := m) (F '' Metric.ball 0 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_258103.main := by
  classical
  intro h1 h2 n hn Γ hΓ hdiv
  by_cases hK : ∃ K : Set (Ball n), IsCompact K ∧ ∀ z : Ball n, ∃ g : Γ, g.val z ∈ K
  · obtain ⟨N, d, sc, c, hm, F, _, himage, hemb, htaut⟩ := h1 n hn Γ hΓ hK
    refine ⟨n, N, d, sc, c, hm, F, hemb, ?_⟩
    rw [himage]
    exact htaut
  · exact h2 n hn Γ hΓ hdiv hK

end OMA.R_mo_258103_R1

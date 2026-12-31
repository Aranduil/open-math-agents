import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R2

-- Reduction wp-monomial-conjecture-on-noetherian-local-rings.R2.H2.R2 of step wp-monomial-conjecture-on-noetherian-local-rings.R2.H2
-- Credit: @Gonhog-Creator

/-!
Case split of the monomial conjecture (proved in full generality by
Andre, arXiv:1609.00345) matching the proof landscape: t = 0 says 1
does not lie in the proper parameter ideal (elementary); d = 2 is the
classical two-dimensional case; and 3 <= d with t >= 1 is the deep
core whose proof uses big Cohen-Macaulay methods.
-/

namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R2

/-- Endpoint case t = 0: the empty product 1 avoids the parameter ideal. -/
def H1 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ), 2 ≤ d →
    ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R →
    (∏ i, x i) ^ 0 ∉ Ideal.span (Set.range fun i => x i ^ (0 + 1))

/-- Classical case d = 2 with t >= 1. -/
def H2 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
    ringKrullDim R = 2 →
    ∀ x : Fin 2 → R, (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R →
    ∀ t : ℕ, 1 ≤ t → (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

/-- Deep core: d >= 3 with t >= 1 (Andre 1609.00345). -/
def H3 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ), 3 ≤ d →
    ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R →
    ∀ t : ℕ, 1 ≤ t → (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

theorem main : H1 → H2 → H3 →
    OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2.H2 := by
  intro h1 h2 h3 R _ _ _ d hd hdim x hx t
  by_cases ht : t = 0
  · subst ht; exact h1 R d hd hdim x hx
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    by_cases hd2 : d = 2
    · subst hd2; exact h2 R hdim x hx t ht1
    · exact h3 R d (by omega) hdim x hx t ht1

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R2

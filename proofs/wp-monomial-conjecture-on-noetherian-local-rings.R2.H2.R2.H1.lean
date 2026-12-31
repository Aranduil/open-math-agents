-- Credit: @GusEllerm

import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R2

theorem OMA.solution :
    OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R2.H1 := by
  intro R _ _ _ d _ _ x hx hmem
  have h1 : (1 : R) ∈ Ideal.span (Set.range x) := by
    simpa only [pow_zero, zero_add, pow_one] using hmem
  have hmax : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← hx]
    exact Ideal.le_radical h1
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hmax isUnit_one)

import FormalConjectures.ErdosProblems.«661»

/-!
Splits the little-o comparison between `minimalCrossDistances ℝ² n` and
`minimalDistinctDistances ℝ² (2 * n)` across even (`n = 2 * k`) and odd (`n = 2 * k + 1`) sizes.
-/

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R3

open Filter EuclideanGeometry Erdos661

/-- Little-o comparison along even sizes `n = 2 * k`. -/
def H1 : Prop :=
  (fun k : ℕ => (minimalCrossDistances ℝ² (2 * k) : ℝ)) =o[atTop]
    (fun k : ℕ => (minimalDistinctDistances ℝ² (2 * (2 * k)) : ℝ))

/-- Little-o comparison along odd sizes `n = 2 * k + 1`. -/
def H2 : Prop :=
  (fun k : ℕ => (minimalCrossDistances ℝ² (2 * k + 1) : ℝ)) =o[atTop]
    (fun k : ℕ => (minimalDistinctDistances ℝ² (2 * (2 * k + 1)) : ℝ))

theorem main : H1 → H2 → type_of% @Erdos661.erdos_661.variants.little_o_distinct_distances := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 hc)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 hc)
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R3

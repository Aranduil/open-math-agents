import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m Δ : ℕ, m ≤ 150 → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    6 ≤ Δ → Δ ≤ 523 →
    H.CliqueFree 3 →
    H.Connected →
    H.maxDegree ≤ Δ →
    (Δ + 1) / 2 + 3 ≤ H.maxDegree →
    (∀ x : Fin m, (Δ + 1) / 2 + 2 ≤ H.degree x) →
    (∀ x : Fin m, ∃ c : Fin m → Fin ((Δ + 1) / 2 + 2),
      ∀ u w : Fin m, u ≠ x → w ≠ x → H.Adj u w → c u ≠ c w) →
    H.Colorable ((Δ + 1) / 2 + 2)

def H2 : Prop :=
  ∀ m Δ : ℕ, 150 < m → m ≤ 300 → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    6 ≤ Δ → Δ ≤ 523 →
    H.CliqueFree 3 →
    H.Connected →
    H.maxDegree ≤ Δ →
    (Δ + 1) / 2 + 3 ≤ H.maxDegree →
    (∀ x : Fin m, (Δ + 1) / 2 + 2 ≤ H.degree x) →
    (∀ x : Fin m, ∃ c : Fin m → Fin ((Δ + 1) / 2 + 2),
      ∀ u w : Fin m, u ≠ x → w ≠ x → H.Adj u w → c u ≠ c w) →
    H.Colorable ((Δ + 1) / 2 + 2)

theorem main : H1 → H2 → OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1_H2_R1.H1 := by
  intro h1 h2 m Δ hhi
  by_cases h : m ≤ 150
  · exact h1 m Δ h
  · exact h2 m Δ (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1_H2_R1_H1_R1

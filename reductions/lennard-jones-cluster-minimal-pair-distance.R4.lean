import OMAStatements.S_lennard_jones_cluster_minimal_pair_distance

/-!
A split by the number of short pairs in an optimal N-point cluster.
With d the minimum distance, count pairs i < j. The condition is that at least
2N − 3 pairs have distance d, or that N ≥ 3 and at least 3N − 6 pairs have
distance at most 1.02d. This split proves nothing by itself.
-/

namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R4

open OMA.S_lennard_jones_cluster_minimal_pair_distance

/-- The minimum distance is at least one in optimal clusters meeting either pair count condition. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), IsOptimal x →
    ∀ i j : Fin N, i ≠ j →
    let d := dist (x i) (x j)
    (∀ a b, a ≠ b → d ≤ dist (x a) (x b)) →
    (2 * N - 3 ≤ Finset.card ((Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => p.1 < p.2 ∧ dist (x p.1) (x p.2) = d)) ∨
     3 ≤ N ∧ 3 * N - 6 ≤ Finset.card ((Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => p.1 < p.2 ∧ dist (x p.1) (x p.2) ≤ 51 / 50 * d))) →
    1 ≤ d

/-- The minimum distance is at least one in optimal clusters meeting neither pair count condition. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), IsOptimal x →
    ∀ i j : Fin N, i ≠ j →
    let d := dist (x i) (x j)
    (∀ a b, a ≠ b → d ≤ dist (x a) (x b)) →
    ¬ (2 * N - 3 ≤ Finset.card ((Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => p.1 < p.2 ∧ dist (x p.1) (x p.2) = d)) ∨
     3 ≤ N ∧ 3 * N - 6 ≤ Finset.card ((Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => p.1 < p.2 ∧ dist (x p.1) (x p.2) ≤ 51 / 50 * d))) →
    1 ≤ d

theorem main : H1 → H2 → type_of% @OMA.S_lennard_jones_cluster_minimal_pair_distance.main := by
  intro h1 h2 N hN x hx i j hij
  let T := (Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 ≠ p.2
  have pair : (i, j) ∈ T := by simp [T, hij]
  obtain ⟨p, hp, lo⟩ := T.exists_min_image (fun p => dist (x p.1) (x p.2)) ⟨_, pair⟩
  have ne := (Finset.mem_filter.mp hp).2
  have near (a b) (hab : a ≠ b) : dist (x p.1) (x p.2) ≤ dist (x a) (x b) :=
    lo (a, b) (by simp [T, hab])
  exact le_trans (Classical.byCases (h1 N hN x hx p.1 p.2 ne near)
    (h2 N hN x hx p.1 p.2 ne near)) (near i j hij)

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R4

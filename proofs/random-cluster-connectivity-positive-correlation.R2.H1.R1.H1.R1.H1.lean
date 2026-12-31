import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1

-- Step random-cluster-connectivity-positive-correlation.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction random-cluster-connectivity-positive-correlation.R2.H1.R1.H1.R1
-- Credit: @sashaMSU

open Finset
open scoped Classical
open OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1 (flip_sum)

/-- On a ground set one edge short of twice the rank, the two nonnegative
component excesses of a forest partition sum to one. Complement pairs its
two orientations and preserves any symmetric weight. -/
private theorem orient_partition {α : Type*} [DecidableEq α] (K : Finset α)
    (n : ℕ) (C : Finset α → ℕ) (hC : ∀ A ⊆ K, C K ≤ C A)
    (hK : K.card + 2 * C K + 1 = 2 * n)
    (w : Finset α → ℤ) (hw : ∀ A ⊆ K, w (K \ A) = w A) :
    let F := fun A : Finset α => A.card + C A = n
    (∑ A ∈ K.powerset with F A ∧ F (K \ A), w A) =
      2 * ∑ A ∈ K.powerset with F A ∧ F (K \ A) ∧ C A = C K, w A := by
  intro F
  let D (A B : Finset α) : ℤ := if F A ∧ F B ∧ C A = C K then w A else 0
  rw [sum_filter, sum_filter, two_mul]
  change _ = (∑ A ∈ K.powerset, D A (K \ A)) + ∑ A ∈ K.powerset, D A (K \ A)
  conv_rhs => rhs; rw [flip_sum K D]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro A h
  have ha := mem_powerset.mp h
  have ca := hC A ha
  have cb := hC (K \ A) sdiff_subset
  have size := card_sdiff_add_card_eq_card ha
  by_cases fa : F A
  · by_cases fb : F (K \ A)
    · have eqA : A.card + C A = n := fa
      have eqB : (K \ A).card + C (K \ A) = n := fb
      have one : C A + C (K \ A) = 2 * C K + 1 := by omega
      by_cases hA : C A = C K
      · have hB : C (K \ A) ≠ C K := by omega
        simp [D, fa, fb, hA, hB]
      · have hB : C (K \ A) = C K := by omega
        simp [D, fa, fb, hA, hB, hw A ha]
    · simp [D, fb]
  · simp [D, fa]

theorem OMA.solution : OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1.H1 := by
  intro n K e f he hf hk F χ
  refine orient_partition K n OMA.S_random_cluster_connectivity_positive_correlation.componentCount
    (fun _ h => OMA.R_random_cluster_connectivity_positive_correlation_R2.count_anti h)
    hk χ ?_
  intro A _
  simp only [χ, mem_sdiff, he, hf, true_and, not_iff_not]

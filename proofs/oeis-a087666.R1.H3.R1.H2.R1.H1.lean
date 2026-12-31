import OMAReductions.R_oeis_a087666_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu for the square-scale sandwich in the parent reduction.
-- Here the comparison is stated for arbitrary nested finite sets.
open Finset

private lemma weightedBounds {ι : Type} (S T : Finset ι) (h : S ⊆ T)
    (f w : ι → ℕ) (s : ℕ) (flat : ∀ i ∈ S, w i = s) (cap : ∀ i ∈ T, w i ≤ s) :
    (s : ℤ) * (∑ i ∈ S, (f i : ℤ)) ≤ ∑ i ∈ T, (f i : ℤ) * w i ∧
    (∑ i ∈ T, (f i : ℤ) * w i) ≤ (s : ℤ) * ∑ i ∈ T, (f i : ℤ) := by
  rw [mul_sum, mul_sum]
  constructor
  · calc
      _ = ∑ i ∈ S, (f i : ℤ) * w i := sum_congr rfl fun i hi => by rw [flat i hi, mul_comm]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (by intros; positivity)
  · apply sum_le_sum
    intro i hi
    rw [mul_comm (s : ℤ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i hi) (by positivity)

theorem OMA.solution : OMA.R_oeis_a087666_R1_H3_R1_H2_R1.H1 := by
  intro f s
  refine weightedBounds (Icc 6 (s^2)) (Icc 6 (s^2+s)) ?_ f (fun j => min s (s^2+s-j)) s ?_ ?_
  · exact Icc_subset_Icc_right (Nat.le_add_right _ _)
  · intro j hj
    have := (mem_Icc.mp hj).2
    exact min_eq_left (by omega)
  · exact fun _ _ => min_le_left _ _


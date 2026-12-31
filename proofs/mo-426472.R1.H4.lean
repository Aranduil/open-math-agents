import OMAReductions.R_mo_426472_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
open Filter Finset Topology

/-- Split off finitely many radii weights before applying the mean
bound to the tail. No uniform bound for individual pair counts is used. -/
theorem OMA.solution : OMA.R_mo_426472_R1.H4 := by
  intro u R hu hr havg δ hd
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (hu.eventually (gt_mem_nhds (show (0:ℝ) < δ/6 by linarith)))
  let C := ∑ n ∈ range K, |u n * R n|
  have hδ : 0 < δ/2 := by linarith
  have hN : ∀ᶠ N : ℕ in atTop, C / (δ/2) ≤ N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [havg,hN] with N hR hc
  have hc' : C ≤ (N:ℝ)*(δ/2) := (div_le_iff₀ hδ).mp hc
  calc
    _ ≤ ∑ n ∈ Icc 2 N, ((if n ∈ range K then |u n * R n| else 0) + δ/6 * R n) := by
      apply sum_le_sum
      intro n _
      split_ifs with hn
      · exact (le_abs_self _).trans (le_add_of_nonneg_right
          (mul_nonneg (by linarith) (hr n)))
      · rw [zero_add]
        exact mul_le_mul_of_nonneg_right (hK n (by simpa using hn)).le (hr n)
    _ ≤ C + δ/6 * (3 * N) := by
      rw [sum_add_distrib, sum_ite_mem, ← mul_sum]
      exact add_le_add
        (sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity))
        (mul_le_mul_of_nonneg_left hR (by linarith))
    _ ≤ _ := by linarith

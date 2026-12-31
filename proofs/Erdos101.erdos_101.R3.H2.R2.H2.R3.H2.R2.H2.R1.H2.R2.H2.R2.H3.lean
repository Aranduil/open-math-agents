import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2

/-! Count low-degree incidences to bound the mass and size of the high-degree set. -/

-- Credit: @sashaMSU
-- The incidence decomposition is from @parker-spec's reduction.

open Finset EuclideanGeometry
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2.H3 := by
  classical
  intro δ hδ n S A hs ht hc hr
  obtain ⟨d, hd⟩ : ∃ d : ℝ² → ℝ, ∀ p, (A.filter (fun L => p ∈ L)).card = d p := ⟨_, fun _ => rfl⟩
  simp only [hd]
  have e := sum_filter_add_sum_filter_not S (fun p => 2 * δ * n ≤ d p) d
  have l := sum_le_card_nsmul (S.filter fun p => ¬ 2 * δ * n ≤ d p) d _ fun p hp =>
    (not_le.1 (mem_filter.1 hp).2).le
  have u := sum_le_card_nsmul (S.filter fun p => 2 * δ * n ≤ d p) d n fun p hp =>
    (hd p).symm.trans_le (Nat.cast_le.2 ((hc p (mem_of_mem_filter p hp)).trans hs))
  have t : ∑ p ∈ S, d p = 4 * A.card := by
    simp only [← hd]
    exact_mod_cast ht
  have c : ((S.filter fun p => ¬ 2 * δ * n ≤ d p).card : ℝ) ≤ n :=
    Nat.cast_le.2 ((card_filter_le _ _).trans hs)
  rw [nsmul_eq_mul] at l u
  have g : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ S.filter (fun p => 2 * δ * n ≤ d p), d p := by
    nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 2 * δ * (n : ℝ))]
  refine ⟨?_, g⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact le_of_mul_le_mul_right (by nlinarith) (Nat.cast_pos.2 hn)

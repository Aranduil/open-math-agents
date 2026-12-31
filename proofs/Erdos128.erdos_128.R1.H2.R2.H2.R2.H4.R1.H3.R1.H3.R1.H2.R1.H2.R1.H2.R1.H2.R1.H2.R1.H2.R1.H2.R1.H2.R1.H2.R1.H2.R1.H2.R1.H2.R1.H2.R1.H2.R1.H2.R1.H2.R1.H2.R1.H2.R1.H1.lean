import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count each crossing edge at both endpoints and charge its excess weight to its eligible pair. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ S P _ f g
  dsimp only
  intro hcross
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let b (x : V) : ℕ := #(S.filter (G.Adj x))
  let k (x : V) : ℕ := ∑ y ∈ Sᶜ, a x y
  let d (x : V) : ℕ := (G.neighborSet x).ncard
  change (∑ y ∈ Sᶜ, f y * b y) ≤ (∑ x ∈ S, g x * (d x - b x)) +
    (∑ x ∈ S, (∑ y ∈ (Sᶜ).filter (P x), (f y - g x)))
  have hb (x : V) : b x = ∑ y ∈ S, a x y := card_filter ..
  have hdeg (x : V) : d x = b x + k x := by
    rw [hb]
    dsimp [d, k]
    rw [← G.coe_neighborFinset, Set.ncard_coe_finset, G.neighborFinset_eq_filter, card_filter]
    exact (sum_add_sum_compl S (a x)).symm
  have hk (x : V) : d x - b x = k x := by
    rw [hdeg]
    omega
  have htranspose (y : V) : (∑ x ∈ S, a x y) = b y := by
    rw [hb]
    exact sum_congr rfl fun x _ => by
      by_cases hxy : G.Adj x y
      · simp [a, hxy, hxy.symm]
      · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
        simp [a, hxy, hyx]
  simp_rw [hk, sum_filter]
  calc
    (∑ y ∈ Sᶜ, f y * b y) = ∑ x ∈ S, ∑ y ∈ Sᶜ, f y * a x y := by
      rw [sum_comm]
      simp_rw [← mul_sum, htranspose]
    _ ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (g x * a x y + if P x y then f y - g x else 0) := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      by_cases hxy : G.Adj x y
      · have hp := hcross x hx y (mem_compl.mp hy) hxy
        simp only [a, if_pos hxy, mul_one, if_pos hp]
        omega
      · simp only [a, if_neg hxy, mul_zero, zero_le]
    _ = _ := by simp_rw [sum_add_distrib, ← mul_sum, k]

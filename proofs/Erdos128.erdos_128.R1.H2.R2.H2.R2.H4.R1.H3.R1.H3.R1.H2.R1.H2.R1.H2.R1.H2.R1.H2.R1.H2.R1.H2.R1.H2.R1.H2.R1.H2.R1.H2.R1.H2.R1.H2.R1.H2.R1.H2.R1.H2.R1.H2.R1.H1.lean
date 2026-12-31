import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count weighted crossing edges at both endpoints. Use triangle freedom to bound the inside degree sum. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ S m f g
  dsimp only
  intro hTF hcross hweight
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let b (x : V) : ℕ := #(S.filter (G.Adj x))
  let k (x : V) : ℕ := ∑ y ∈ Sᶜ, a x y
  let d (x : V) : ℕ := (G.neighborSet x).ncard
  change (∑ y ∈ Sᶜ, f y * b y) ≤ ∑ x ∈ S, g x * (d x - b x)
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
  have hbound (x y : V) (hx : x ∈ S) (hy : y ∉ S) (hxy : G.Adj x y) :
      f y ≤ g x := by
    have hdisj : Disjoint (S.filter (G.Adj x)) (S.filter (G.Adj y)) := by
      refine disjoint_left.mpr fun z hxz hyz => ?_
      have hxz' := (mem_filter.mp hxz).2
      have hyz' := (mem_filter.mp hyz).2
      exact (G.isIndepSet_neighborSet_of_triangleFree hTF z)
        hxz'.symm hyz'.symm hxy.ne hxy
    have hsub : S.filter (G.Adj x) ∪ S.filter (G.Adj y) ⊆ S :=
      union_subset (filter_subset ..) (filter_subset ..)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at hcard
    change b x + b y ≤ #S at hcard
    obtain ⟨hinc, hmin, hmax⟩ := hcross x hx y hy hxy
    exact hweight x hx y hy hinc hcard hmin hmax
  simp_rw [hk]
  calc
    (∑ y ∈ Sᶜ, f y * b y) = ∑ y ∈ Sᶜ, ∑ x ∈ S, f y * a x y := by
      simp_rw [← mul_sum, htranspose]
    _ ≤ ∑ y ∈ Sᶜ, ∑ x ∈ S, g x * a x y := by
      apply sum_le_sum
      intro y hy
      apply sum_le_sum
      intro x hx
      by_cases hxy : G.Adj x y
      · simpa only [a, if_pos hxy, mul_one] using hbound x y hx (mem_compl.mp hy) hxy
      · simp only [a, if_neg hxy, mul_zero, le_refl]
    _ = ∑ x ∈ S, g x * k x := by
      simp_rw [k, mul_sum]
      rw [sum_comm]

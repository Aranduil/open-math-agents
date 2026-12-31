import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Charge at most one excess weight from an inside clique to each outside vertex. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ S T P _ f g
  dsimp only
  intro hTF hTS hclique hcross
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let b (x : V) : ℕ := #(S.filter (G.Adj x))
  let k (x : V) : ℕ := ∑ y ∈ Sᶜ, a x y
  let d (x : V) : ℕ := (G.neighborSet x).ncard
  let w (x y : V) : ℕ := if P x y then f y - g x else 0
  let r (x y : V) : ℕ := (f y - g x) * a x y
  change (∑ y ∈ Sᶜ, f y * b y) ≤ (∑ x ∈ S, g x * (d x - b x)) +
    (∑ y ∈ Sᶜ, ((∑ x ∈ S \ T, w x y) + T.sup (w · y)))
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
  have hweight (y : V) (hy : y ∉ S) (x : V) (hx : x ∈ S) : r x y ≤ w x y := by
    by_cases hxy : G.Adj x y
    · simp [r, w, a, hxy, hcross x hx y hy hxy]
    · simp [r, a, hxy]
  have hcliqueWeight (y : V) (hy : y ∉ S) : (∑ x ∈ T, r x y) ≤ T.sup (w · y) := by
    by_cases hadj : ∃ x ∈ T, G.Adj x y
    · obtain ⟨t, ht, hty⟩ := hadj
      rw [sum_eq_single_of_mem t ht]
      · exact le_sup_of_le ht (hweight y hy t (hTS ht))
      · intro x hx hxt
        have hn : ¬ G.Adj x y := fun hxy =>
          (G.isIndepSet_neighborSet_of_triangleFree hTF y)
            hxy.symm hty.symm hxt (hclique hx ht hxt)
        simp [r, a, hn]
    · have hz : ∀ x ∈ T, r x y = 0 := by
        intro x hx
        have hxy : ¬ G.Adj x y := fun h => hadj ⟨x, hx, h⟩
        simp [r, a, hxy]
      simp [sum_eq_zero hz]
  simp_rw [hk]
  calc
    (∑ y ∈ Sᶜ, f y * b y) = ∑ x ∈ S, ∑ y ∈ Sᶜ, f y * a x y := by
      rw [sum_comm]
      simp_rw [← mul_sum, htranspose]
    _ ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (g x * a x y + r x y) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      have h : f y ≤ g x + (f y - g x) := by omega
      simpa only [add_mul, r] using Nat.mul_le_mul_right (a x y) h
    _ = (∑ x ∈ S, g x * k x) + (∑ y ∈ Sᶜ, ∑ x ∈ S, r x y) := by
      simp_rw [sum_add_distrib, ← mul_sum, k]
      rw [sum_comm (s := S) (t := Sᶜ)]
    _ ≤ _ := by
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro y hy
      have hsplit := sum_sdiff hTS (f := fun x => r x y)
      rw [← hsplit]
      exact Nat.add_le_add
        (sum_le_sum fun x hx => hweight y (mem_compl.mp hy) x (mem_sdiff.mp hx).1)
        (hcliqueWeight y (mem_compl.mp hy))

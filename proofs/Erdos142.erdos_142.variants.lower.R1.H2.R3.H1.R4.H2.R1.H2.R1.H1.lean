import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R1.H1 := by
  intro k N S hk hS hAP
  have h1 : S.card ≤ (N + k - 1) / k * (k - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (x - 1) / k)
      (t := Finset.range ((N + k - 1) / k)) fun x hx => ?_]
    · refine (Finset.sum_le_card_nsmul _ _ (k - 1) fun j _ => ?_).trans (by simp)
      by_contra h
      have := Finset.eq_of_subset_of_card_le (s := {x ∈ S | (x - 1) / k = j})
        (t := Finset.Icc (j * k + 1) (j * k + k)) (fun x hx => by
          obtain ⟨hxS, rfl⟩ := Finset.mem_filter.1 hx
          have := Nat.div_mul_le_self (x - 1) k
          have := Nat.lt_div_mul_add (a := x - 1) (b := k) (by omega)
          have := Finset.mem_Icc.1 (hS hxS)
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩) (by rw [Nat.card_Icc]; omega)
      have := hAP (Finset.Icc (j * k + 1) (j * k + k) : Set ℕ)
        (by rw [← this]; exact Finset.coe_subset.2 (Finset.filter_subset _ _))
        ⟨j * k + 1, 1, by simp, by
          ext x
          simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq, smul_eq_mul, mul_one,
            Nat.cast_lt]
          exact ⟨fun h => ⟨x - (j * k + 1), by omega, by omega⟩, by rintro ⟨n, hn, rfl⟩; omega⟩⟩
      exact absurd this (by exact_mod_cast (by omega : ¬ k ≤ 1))
    · have := Finset.mem_Icc.1 (hS hx)
      have := Nat.add_div_right (x - 1) (show 0 < k by omega)
      have := Nat.div_le_div_right (c := k) (show x - 1 + k ≤ N + k - 1 by omega)
      exact Finset.mem_range.2 (show (x - 1) / k < (N + k - 1) / k by omega)
  nlinarith [Nat.mul_div_le (N + k - 1) k, Nat.mul_le_mul_left (k * (k - 1)) h1,
    Nat.mul_le_mul_left (k - 1) (Nat.mul_div_le (N + k - 1) k)]

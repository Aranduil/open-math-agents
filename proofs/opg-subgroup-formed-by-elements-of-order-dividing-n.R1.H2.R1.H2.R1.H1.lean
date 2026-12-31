import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1_H2_R1

-- Step opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R1.H2.R1
-- Credit: @CainMinami
-- H1 := ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), Fintype.card G ≤ 10 → 0 < n → n ∣ Fintype.card G →     (¬ ∃ (L : Subgroup G) (K : Subgroup L) (p a : ℕ),       K.Normal ∧ p.Prime ∧ n = p ^ (a + 1) * Nat.card K ∧ n ∣ Nat.card L) →     {x : G | x ^ n = 1}.ncard = n →     (∃ a b : G, a * b ≠ b * a) →     ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1_H2_R1.H1 := by
  intro G _ _ n hcard hn0 hdvd hno _ _
  by_cases h1 : n = 1
  · subst h1
    refine ⟨⊥, fun x => ?_⟩
    simp
  · by_cases htop : n = Fintype.card G
    · subst htop
      refine ⟨⊤, fun x => ?_⟩
      simp [pow_card_eq_one]
    · exfalso
      obtain ⟨k, hk⟩ := hdvd
      have hk_ge : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp at hk
        · simp at hk
          exact absurd hk.symm htop
        · omega
      have hmul : n * 2 ≤ n * k := Nat.mul_le_mul_left n hk_ge
      have hpp : ∃ p a : ℕ, p.Prime ∧ n = p ^ (a + 1) := by
        have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hn_cases with rfl | rfl | rfl | rfl
        · exact ⟨2, 0, Nat.prime_two, rfl⟩
        · exact ⟨3, 0, Nat.prime_three, rfl⟩
        · exact ⟨2, 1, Nat.prime_two, rfl⟩
        · exact ⟨5, 0, Nat.prime_five, rfl⟩
      rcases hpp with ⟨p, a, hp, hna⟩
      refine hno ⟨⊤, ⊥, p, a, inferInstance, hp, ?_, ?_⟩
      · have hbot : Nat.card (⊥ : Subgroup (⊤ : Subgroup G)) = 1 := by
          simp
        rw [hbot, mul_one]
        exact hna
      · have htop_card : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
          rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
        rw [htop_card]
        exact ⟨k, hk⟩

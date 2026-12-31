import OMAStatements.S_mo_193712_c2

section

open Finset MulAction OMA.S_mo_193712_c2

private lemma rep {G Ω : Type} [Group G] [MulAction G Ω] {τ : orbitRel.Quotient G Ω → Ω}
    (hτ : ∀ q, ⟦τ q⟧ = q) {g : G} {q ω} (h : g • τ q = ω) : ⟦ω⟧ = q :=
  h ▸ (Quotient.sound (mem_orbit _ _)).trans (hτ q)

theorem OMA.solution : type_of% @OMA.S_mo_193712_c2.main :=
  ⟨fun τ H hcov ω => by
    refine (Nat.card_mono (H.finite_toSet.image (· • τ ⟦ω⟧)) fun x hx => ?_).trans
      ((Nat.card_image_le H.finite_toSet).trans_eq (Nat.card_eq_finsetCard H))
    obtain ⟨h, hh, q, e⟩ := hcov.2 x
    rw [← rep hcov.1 e, Quotient.sound hx] at e
    exact ⟨h, hh, e⟩,
  fun {G Ω} _ _ _ _ _ m hm hmo τ hτ => by
    classical
    have hk := Nat.lt_floor_add_one (Real.log (Fintype.card Ω))
    rw [← Nat.cast_add_one] at hk
    generalize ⌊Real.log (Fintype.card Ω)⌋₊ + 1 = k at hk ⊢
    let T (ω : Ω) : Finset G := {g | g • τ ⟦ω⟧ = ω}
    have hS : ∀ ω, ((T ω)ᶜ.card : ℝ) ≤ (1 - 1 / m) * Fintype.card G := fun ω => by
      obtain ⟨a, ha⟩ : ω ∈ orbit G (τ ⟦ω⟧) := Quotient.exact (hτ _).symm
      have h1 : Nat.card (stabilizer G ω) ≤ (T ω).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact card_le_card_of_injOn (· * a) (fun s hs => by simp_all [T, mul_smul])
          (mul_left_injective a).injOn
      have h2 : (Fintype.card G : ℝ) / m ≤ (T ω).card := by
        rw [div_le_iff₀ (by positivity), ← Nat.card_eq_fintype_card, ← (stabilizer G ω).card_mul_index,
          index_stabilizer, ← Nat.card_coe_set_eq]
        exact_mod_cast Nat.mul_le_mul h1 (hmo ω)
      rw [card_compl, Nat.cast_sub (card_le_univ _), one_sub_mul, one_div_mul_eq_div]
      linarith
    obtain ⟨f, hf⟩ : ∃ f : Fin (m * k) → G, ∀ ω, ∃ i, f i ∈ T ω := by
      by_contra! h
      have h1 : univ ⊆ univ.biUnion fun ω => Fintype.piFinset fun _ : Fin (m * k) => (T ω)ᶜ :=
        fun f _ => by simpa using h f
      have h2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h1).trans card_biUnion_le)
      simp only [card_univ, Fintype.card_fun, Fintype.card_piFinset_const, Fintype.card_fin,
        Nat.cast_sum, Nat.cast_pow] at h2
      replace h2 := h2.trans (sum_le_card_nsmul _ _ _ fun ω _ =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hS ω) (m * k))
      rw [nsmul_eq_mul, mul_pow, card_univ, ← mul_assoc] at h2
      have h3 : (1 - 1 / (m : ℝ)) ^ (m * k) ≤ (Real.exp k)⁻¹ := by
        rw [pow_mul, ← Real.exp_neg, ← mul_neg_one, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (div_le_self zero_le_one (mod_cast hm))) _)
          (Real.one_sub_div_pow_le_exp_neg (mod_cast hm)) _
      exact (((le_mul_iff_one_le_left (by positivity)).1 h2).trans
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))).not_gt
          ((div_lt_one (Real.exp_pos _)).2 ((Real.le_exp_log _).trans_lt (Real.exp_lt_exp.2 hk)))
    refine ⟨univ.image f, ⟨hτ, fun ω => ?_⟩, card_image_le.trans (card_fin _).le⟩
    obtain ⟨i, hi⟩ := hf ω
    exact ⟨_, mem_image_of_mem f (mem_univ i), _, (mem_filter.1 hi).2⟩,
  fun ℓ hℓ => by
    let G := Multiplicative (Fin ℓ → ZMod 2)
    have hst : ∀ ω : RavskyOmega ℓ, (stabilizer G ω : Set _) =
        {1, Multiplicative.ofAdd ω.1.1} := by
      rintro ⟨g, r⟩
      induction r using Quotient.ind with | _ y => ?_
      ext a
      refine mem_stabilizer_iff.trans (sigma_mk_injective.eq_iff.trans (Quotient.eq.trans ?_))
      exact or_congr add_eq_right (by rw [add_comm y, add_left_inj]; rfl)
    refine ⟨fun ω => ?_, ⟨Quotient.out, univ.erase 1, ⟨Quotient.out_eq, fun ω => ?_⟩, by simp⟩, ?_⟩
    · have h := (stabilizer G ω).card_mul_index
      rw [index_stabilizer, ← SetLike.coe_sort_coe, hst, Nat.card_coe_set_eq, Set.ncard_pair] at h
      · simpa [G, ← mul_pow_sub_one (show ℓ ≠ 0 by omega)] using h
      · exact ω.1.2.symm
    · obtain ⟨a, ha⟩ := Quotient.mk_out (s := orbitRel G _) ω
      have e := eq_inv_smul_iff.2 ha
      by_cases h : a = 1
      · simp [h] at e
        exact ⟨.ofAdd ω.1.1, mem_erase.2 ⟨ω.1.2, mem_univ _⟩, ⟦ω⟧, by rw [← e]; exact (hst ω).ge (.inr rfl)⟩
      · exact ⟨a⁻¹, mem_erase.2 ⟨inv_ne_one.2 h, mem_univ _⟩, ⟦ω⟧, e.symm⟩
    · rintro _ ⟨τ, H, hcov, rfl⟩
      by_contra! hlt
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < Hᶜ.card by simp [card_compl]; omega)
      simp at hx hy
      let g : {g : Fin ℓ → ZMod 2 // g ≠ 0} := ⟨(x⁻¹ * y).toAdd, fun h => hxy (inv_mul_eq_one.1 h)⟩
      let q : orbitRel.Quotient G (RavskyOmega ℓ) := ⟦⟨g, ⟦0⟧⟩⟧
      have hz : (τ q).1 = g := by
        obtain ⟨a, ha⟩ := Quotient.exact (hcov.1 q)
        exact congrArg Sigma.fst ha.symm
      obtain ⟨h, hh, q', e⟩ := hcov.2 (x • τ q)
      obtain rfl : q = q' := (hcov.1 q).symm.trans ((Quotient.sound (mem_orbit _ x)).symm.trans (rep hcov.1 e))
      rcases (hst (τ q)).le (show (x⁻¹ * h) • τ q = τ q by rw [mul_smul, e, inv_smul_smul]) with h1 | h1
      · exact hx (inv_mul_eq_one.1 h1 ▸ hh)
      · rw [hz] at h1
        exact hy (mul_left_cancel (a := x⁻¹) h1 ▸ hh)⟩

end
